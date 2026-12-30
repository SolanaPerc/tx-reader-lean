//! For scripts/check-network.sh. Reads one transaction in hex per line and answers with one line each: whether the validator's
//! reader (agave-transaction-view) takes it, and `refused` or the fields that solana-sdk reads, as tests/Batch.lean writes them,
//! without the look-ups and the roles.
use agave_transaction_view::transaction_view::SanitizedTransactionView;
use solana_message::VersionedMessage;
use solana_transaction::versioned::VersionedTransaction;
use std::io::{stdin, Read};

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|x| format!("{x:02x}")).collect()
}

fn fields(t: &VersionedTransaction, bytes: &[u8]) -> String {
    let (m, h) = (&t.message, t.message.header());
    let value = |v: Option<u64>| v.map_or("-".to_string(), |v| v.to_string());
    let version = match m {
        VersionedMessage::Legacy(_) => "legacy".to_string(),
        VersionedMessage::V0(_) => "v0".to_string(),
        VersionedMessage::V1(m) => {
            let c = &m.config;
            let rest = [c.compute_unit_limit, c.loaded_accounts_data_size_limit, c.heap_size].map(|v| value(v.map(u64::from)));
            format!("v1:{},{}", value(c.priority_fee), rest.join(","))
        }
    };
    let list = |l: Vec<String>| l.join(",");
    assert!(wincode::serialize(t).unwrap() == bytes, "written differently: {}", hex(bytes));
    [
        version,
        list(t.signatures.iter().map(|s| hex(s.as_ref())).collect()),
        format!("{},{},{}", h.num_required_signatures, h.num_readonly_signed_accounts, h.num_readonly_unsigned_accounts),
        list(m.static_account_keys().iter().map(|k| hex(k.as_ref())).collect()),
        hex(m.recent_blockhash().as_ref()),
        list(m.instructions().iter().map(|x| format!("{}:{}:{}", x.program_id_index, hex(&x.accounts), hex(&x.data))).collect()),
    ]
    .join(" ")
}

fn main() {
    let mut text = String::new();
    stdin().read_to_string(&mut text).unwrap();
    for line in text.lines() {
        let bytes: Vec<u8> = (0..line.len() / 2).map(|i| u8::from_str_radix(&line[2 * i..2 * i + 2], 16).unwrap()).collect();
        let validator = SanitizedTransactionView::try_new_sanitized(&bytes[..]).is_ok();
        let sdk = wincode::deserialize_exact::<VersionedTransaction>(&bytes).ok().filter(|t| t.sanitize().is_ok());
        println!("{} {}", if validator { "read" } else { "refused" }, sdk.map_or("refused".to_string(), |t| fields(&t, &bytes)));
    }
}
