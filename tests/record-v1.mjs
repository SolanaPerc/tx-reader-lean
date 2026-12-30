// Adds real transactions of version 1 to tests/transactions.json, from a public mainnet RPC node, with read-only calls: the raw
// bytes, how the node reads the instructions ("jsonParsed"), and how it reads the settings ("transactionConfig").
//   node tests/record-v1.mjs [RPC URL]
// It keeps one transaction for each new feature: which settings are set, which actions, one or more signers, very short, longer
// than 1232 bytes, almost 4096 bytes, no instruction at all. What is already in the file stays.
// The file is in the repository, so the tests do not need this script or the network.
import fs from "node:fs";

const url = process.argv[2] ?? "https://api.mainnet-beta.solana.com";
const file = new URL("./transactions.json", import.meta.url);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

async function call(method, params) {
  for (let i = 0; ; i++) {
    const r = await fetch(url, {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
    });
    const body = await r.json().catch(() => ({}));
    if (body.result !== undefined) return body.result;
    if (i === 4) throw new Error(`${method}: ${r.status} ${JSON.stringify(body.error)}`);
    await sleep(4000);
  }
}

const options = { maxSupportedTransactionVersion: 1, commitment: "finalized" };
const recorded = JSON.parse(fs.readFileSync(file, "utf8"));
for (const t of recorded)
  if (t.version === 1 && !t.config) {
    const r = await call("getTransaction", [t.signature, { ...options, encoding: "jsonParsed" }]);
    t.config = r.transaction.message.transactionConfig;
    await sleep(1500);
  }

const known = /^(1111|Compute|Token|AToken)/;
const seen = new Map();
const tip = await call("getSlot", [{ commitment: "finalized" }]);
for (let n = 0; n < 30; n++) {
  const slot = tip - 50 - n * 1511;
  let raw, parsed;
  try {
    raw = await call("getBlock", [slot, { ...options, transactionDetails: "full", rewards: false, encoding: "base64" }]);
    await sleep(1500);
    parsed = await call("getBlock", [slot, { ...options, transactionDetails: "full", rewards: false, encoding: "jsonParsed" }]);
    await sleep(1500);
  } catch (e) {
    console.log(`slot ${slot}: ${e.message}`);
    continue;
  }
  parsed.transactions.forEach((p, i) => {
    if (p.version !== 1) return;
    const { message, signatures } = p.transaction, config = message.transactionConfig;
    const base64 = raw.transactions[i].transaction[0], size = Buffer.from(base64, "base64").length;
    const instructions = message.instructions.map((x) =>
      x.parsed && typeof x.parsed === "object" ? { program: x.programId, type: x.parsed.type, info: x.parsed.info } : { program: x.programId });
    const features = ["settings " + Object.keys(config).filter((k) => config[k] !== null).sort().join(" "),
      `${Math.min(signatures.length, 3)} signers`,
      size < 300 ? "very short" : size > 4000 ? "almost 4096 bytes" : size > 1232 ? "longer than 1232 bytes" : "ordinary size",
      ...(instructions.length ? [] : ["no instruction"]),
      ...instructions.filter((x) => known.test(x.program)).map((x) => `${x.program} ${x.type ?? ""}`),
      ...(instructions.length && instructions.every((x) => x.type || /^Compute/.test(x.program)) ? [`only known programs, ${Math.min(instructions.length, 4)}`] : [])];
    if (!features.some((f) => !(seen.get(f) >= 2))) return;
    for (const f of features) seen.set(f, (seen.get(f) ?? 0) + 1);
    recorded.push({ slot, signature: signatures[0], version: 1, base64, config, instructions });
  });
  console.log(`slot ${slot}: ${recorded.filter((t) => t.version === 1).length} of version 1`);
}
fs.writeFileSync(file, "[\n" + recorded.map((t) => JSON.stringify(t)).join(",\n") + "\n]\n");
console.log([...seen].map(([f, n]) => `${n}  ${f}`).sort().join("\n"));
