import TxReader.Statements

/-!
# TxReader.Proofs.Parse

Each reader is the exact opposite of its writer (`Reads`). The claims `a` and `b` follow from that in one step.
-/

set_option autoImplicit false

namespace TxReader

/-- `read` accepts exactly the bytes that `write` makes from good values, and leaves the rest alone. -/
def Reads {α : Type} (read : Reader α) (write : α → Bytes) (Good : α → Prop) : Prop :=
  ∀ (b : Bytes) (a : α) (rest : Bytes), read b = .ok (a, rest) ↔ Good a ∧ b = write a ++ rest

theorem bind_ok {α β : Type} (x : Except Problem α) (f : α → Except Problem β) (c : β) :
    (x >>= f) = .ok c ↔ ∃ a, x = .ok a ∧ f a = .ok c := by
  cases x <;> simp [bind, Except.bind]

theorem need_ok (c : Prop) [Decidable c] (p : Problem) (u : Unit) : need c p = .ok u ↔ c := by
  unfold need; split <;> simp_all

theorem reads_byte : Reads readByte (fun x => [x]) (fun _ => True) := by
  intro b a rest
  cases b <;> simp [readByte]

theorem reads_many {α : Type} {read : Reader α} {write : α → Bytes} {Good : α → Prop} (h : Reads read write Good) (n : Nat) :
    Reads (readMany read n) (fun l => l.flatMap write) (fun l => l.length = n ∧ ∀ a ∈ l, Good a) := by
  induction n with
  | zero =>
    intro b l rest
    cases l <;> simp [readMany]
  | succ n ih =>
    intro b l rest
    simp only [readMany, bind_ok, Prod.exists]
    constructor
    · rintro ⟨x, b1, h1, xs, b2, h2, h3⟩
      obtain ⟨g1, rfl⟩ := (h _ _ _).1 h1
      obtain ⟨⟨g2, g3⟩, rfl⟩ := (ih _ _ _).1 h2
      simp only [Except.ok.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      refine ⟨⟨by simp [g2], ?_⟩, by simp⟩
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact g1
      · exact g3 a ha
    · rintro ⟨⟨hl, hg⟩, rfl⟩
      cases l with
      | nil => simp at hl
      | cons x xs =>
        refine ⟨x, xs.flatMap write ++ rest, (h _ _ _).2 ⟨hg x (by simp), by simp⟩, xs, rest,
          (ih _ _ _).2 ⟨⟨by simpa using hl, fun a ha => hg a (by simp [ha])⟩, rfl⟩, rfl⟩

theorem reads_bytes (n : Nat) : Reads (readMany readByte n) id (fun l => l.length = n) := by
  intro b l rest
  rw [reads_many reads_byte n b l rest]
  simp

theorem ofNat_eq {n : Nat} {x : UInt8} (h : x.toNat = n) : UInt8.ofNat n = x := by
  subst h; simp

theorem reads_length : Reads readLength writeLength (· < 65536) := by
  intro b n rest
  constructor
  · intro h
    unfold readLength at h
    split at h
    · simp at h
    rename_i x b
    have hx := x.toNat_lt
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by omega, by simp [writeLength, *]⟩
    split at h
    · simp at h
    rename_i y b
    have hy := y.toNat_lt
    split at h
    · simp at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨h, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      rw [writeLength, ite_eq_right (by omega), ite_eq_left (by omega), ofNat_eq (x := x) (by omega), ofNat_eq (x := y) (by omega)]
      rfl
    split at h
    · simp at h
    rename_i z b
    have hz := z.toNat_lt
    split at h
    · simp at h
    split at h
    · simp at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h, rfl⟩ := h
    refine ⟨by omega, ?_⟩
    rw [writeLength, ite_eq_right (by omega), ite_eq_right (by omega), ofNat_eq (x := x) (by omega), ofNat_eq (x := y) (by omega),
      ofNat_eq (x := z) (by omega)]
    rfl
  · rintro ⟨hn, rfl⟩
    have small : ∀ k, k < 256 → (UInt8.ofNat k).toNat = k := fun k hk => by simp; omega
    unfold writeLength
    split
    · simp only [List.cons_append, List.nil_append, readLength, small n (by omega)]
      rw [ite_eq_left (by omega)]
    split
    · simp only [List.cons_append, List.nil_append, readLength, small (n % 128 + 128) (by omega), small (n / 128) (by omega)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 2; omega
    · simp only [List.cons_append, List.nil_append, readLength, small (n % 128 + 128) (by omega),
        small (n / 128 % 128 + 128) (by omega), small (n / 16384) (by omega)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 2; omega

theorem reads_list {α : Type} {read : Reader α} {write : α → Bytes} {Good : α → Prop} (h : Reads read write Good) :
    Reads (readList read) (writeList write) (fun l => l.length < 65536 ∧ ∀ a ∈ l, Good a) := by
  intro b l rest
  simp only [readList, writeList, bind_ok, Prod.exists, reads_length _ _ _, reads_many h _ _ _ _]
  constructor
  · rintro ⟨n, b1, ⟨hn, rfl⟩, ⟨rfl, hg⟩, rfl⟩
    exact ⟨⟨hn, hg⟩, by simp⟩
  · rintro ⟨⟨hn, hg⟩, rfl⟩
    exact ⟨_, _, ⟨hn, by rw [List.append_assoc]⟩, ⟨rfl, hg⟩, rfl⟩

theorem reads_byteList : Reads (readList readByte) writeBytes (fun l => l.length < 65536) := by
  intro b l rest
  rw [reads_list reads_byte b l rest]
  simp [writeList, writeBytes]

def GoodInstruction (ix : Instruction) : Prop := ix.accounts.length < 65536 ∧ ix.data.length < 65536

theorem reads_instruction : Reads readInstruction writeInstruction GoodInstruction := by
  intro b ix rest
  simp only [readInstruction, bind_ok, Prod.exists, reads_byte _ _ _, reads_byteList _ _ _, Except.ok.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨p, b1, ⟨-, rfl⟩, as, b2, ⟨h1, rfl⟩, d, b3, ⟨h2, rfl⟩, rfl, rfl⟩
    exact ⟨⟨h1, h2⟩, by simp [writeInstruction]⟩
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    exact ⟨_, _, ⟨trivial, by simp only [writeInstruction, List.append_assoc]⟩, _, _, ⟨h1, rfl⟩, _, _, ⟨h2, rfl⟩, rfl, rfl⟩

def GoodLookup (l : Lookup) : Prop := l.table.length = 32 ∧ l.writable.length < 65536 ∧ l.readOnly.length < 65536

theorem reads_lookup : Reads readLookup writeLookup GoodLookup := by
  intro b l rest
  simp only [readLookup, bind_ok, Prod.exists, reads_bytes _ _ _ _, reads_byteList _ _ _, Except.ok.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨t, b1, ⟨h0, rfl⟩, w, b2, ⟨h1, rfl⟩, r, b3, ⟨h2, rfl⟩, rfl, rfl⟩
    exact ⟨⟨h0, h1, h2⟩, by simp [writeLookup]⟩
  · rintro ⟨⟨h0, h1, h2⟩, rfl⟩
    exact ⟨_, _, ⟨h0, by simp only [writeLookup, List.append_assoc, id]⟩, _, _, ⟨h1, rfl⟩, _, _, ⟨h2, rfl⟩, rfl, rfl⟩

theorem reads_header : Reads readHeader (fun h => [h.signers, h.readOnlySigners, h.readOnlyOthers]) (fun _ => True) := by
  intro b h rest
  simp only [readHeader, bind_ok, Prod.exists, reads_byte _ _ _, Except.ok.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, ⟨-, rfl⟩, _, _, ⟨-, rfl⟩, _, _, ⟨-, rfl⟩, rfl, rfl⟩
    simp
  · rintro ⟨-, rfl⟩
    exact ⟨_, _, ⟨trivial, rfl⟩, _, _, ⟨trivial, rfl⟩, _, _, ⟨trivial, rfl⟩, rfl, rfl⟩

/-! ## Version 1 -/

theorem littleEndian_length (n v : Nat) : (littleEndian n v).length = n := by
  induction n generalizing v <;> simp_all [littleEndian]

theorem ofLittleEndian_littleEndian (n v : Nat) (h : v < 256 ^ n) : ofLittleEndian (littleEndian n v) = v := by
  induction n generalizing v with
  | zero => simp at h; simp [littleEndian, ofLittleEndian, h]
  | succ n ih =>
    have : v / 256 < 256 ^ n := by rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.pow_succ] at h; exact h
    simp only [littleEndian, ofLittleEndian, ih _ this, UInt8.toNat_ofNat']
    omega

theorem littleEndian_one (n : Nat) : littleEndian 1 n = [UInt8.ofNat n] := by
  simp only [littleEndian, List.cons.injEq, and_true]
  exact UInt8.toNat_inj.1 (by simp)

theorem ofLittleEndian_lt (l : Bytes) : ofLittleEndian l < 256 ^ l.length := by
  induction l with
  | nil => simp [ofLittleEndian]
  | cons x l ih =>
    have := x.toNat_lt
    simp only [ofLittleEndian, List.length_cons, Nat.pow_succ]; omega

theorem littleEndian_ofLittleEndian (l : Bytes) : littleEndian l.length (ofLittleEndian l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have := x.toNat_lt
    have e1 : (x.toNat + 256 * ofLittleEndian l) % 256 = x.toNat := by omega
    have e2 : (x.toNat + 256 * ofLittleEndian l) / 256 = ofLittleEndian l := by omega
    simp [littleEndian, ofLittleEndian, e1, e2, ih]

theorem reads_number (n : Nat) : Reads (readNumber n) (littleEndian n) (· < 256 ^ n) := by
  intro b v rest
  simp only [readNumber, bind_ok, Prod.exists, reads_bytes _ _ _ _, Except.ok.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨l, _, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact ⟨ofLittleEndian_lt l, by rw [littleEndian_ofLittleEndian]; rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, _, ⟨littleEndian_length n v, rfl⟩, ofLittleEndian_littleEndian n v h, rfl⟩

theorem reads_u64 : Reads readU64 (fun v => littleEndian 8 v.toNat) (fun _ => True) := by
  intro b v rest
  simp only [readU64, bind_ok, Prod.exists, reads_number _ _ _ _, Except.ok.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨n, _, ⟨h, rfl⟩, rfl, rfl⟩
    exact ⟨trivial, by rw [UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using h)]⟩
  · rintro ⟨-, rfl⟩
    exact ⟨_, _, ⟨by have := v.toNat_lt; omega, rfl⟩, by simp, rfl⟩

theorem reads_u32 : Reads readU32 (fun v => littleEndian 4 v.toNat) (fun _ => True) := by
  intro b v rest
  simp only [readU32, bind_ok, Prod.exists, reads_number _ _ _ _, Except.ok.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨n, _, ⟨h, rfl⟩, rfl, rfl⟩
    exact ⟨trivial, by rw [UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size] using h)]⟩
  · rintro ⟨-, rfl⟩
    exact ⟨_, _, ⟨by have := v.toNat_lt; omega, rfl⟩, by simp, rfl⟩

theorem reads_if {α : Type} {read : Reader α} {write : α → Bytes} (h : Reads read write (fun _ => True)) (there : Bool) :
    Reads (readIf there read) (writeOption write) (fun o => o.isSome = there) := by
  intro b o rest
  cases there
  · cases o <;> simp [readIf, writeOption, eq_comm]
  · cases o <;> simp [readIf, writeOption, bind_ok, h _ _ _]

/-- The mask and the values together: what is read is what would be written, and no other mask is read. -/
theorem readConfig_iff (mask : Nat) (b : Bytes) (c : Config) (rest : Bytes) :
    readConfig mask b = .ok (c, rest) ↔ mask = c.mask ∧ b = writeConfig c ++ rest := by
  simp only [readConfig, bind_ok, need_ok, Prod.exists, reads_if reads_u64 _ _ _ _, reads_if reads_u32 _ _ _ _,
    Except.ok.injEq, Prod.mk.injEq, exists_and_left, exists_const]
  constructor
  · rintro ⟨h1, h2, f, _, ⟨hf, rfl⟩, u, _, ⟨hu, rfl⟩, d, _, ⟨hd, rfl⟩, w, _, ⟨hw, rfl⟩, rfl, rfl⟩
    refine ⟨?_, by simp [writeConfig]⟩
    simp only [Config.mask, hf, hu, hd, hw, decide_eq_true_eq]
    repeat' split
    all_goals omega
  · rintro ⟨rfl, rfl⟩
    obtain ⟨f, u, d, w⟩ := c
    refine ⟨?_, ?_, f, _, ⟨?_, by simp only [writeConfig, List.append_assoc]⟩, u, _, ⟨?_, rfl⟩, d, _, ⟨?_, rfl⟩, w, _,
      ⟨?_, rfl⟩, rfl, rfl⟩ <;>
      cases f <;> cases u <;> cases d <;> cases w <;> simp [Config.mask]

def headOf (ix : Instruction) : InstructionHead := (ix.program, ix.accounts.length, ix.data.length)

theorem reads_head : Reads readInstructionHead (fun h => [h.1] ++ littleEndian 1 h.2.1 ++ littleEndian 2 h.2.2)
    (fun h => h.2.1 < 256 ∧ h.2.2 < 65536) := by
  rintro b ⟨p, n, k⟩ rest
  simp only [readInstructionHead, bind_ok, Prod.exists, reads_byte _ _ _, reads_number _ _ _ _, Except.ok.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, ⟨-, rfl⟩, _, _, ⟨h1, rfl⟩, _, _, ⟨h2, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩
    exact ⟨⟨h1, h2⟩, by simp⟩
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    exact ⟨_, _, ⟨trivial, by simp only [List.append_assoc]⟩, _, _, ⟨h1, rfl⟩, _, _, ⟨h2, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩

theorem writeHead_eq (ix : Instruction) :
    writeInstructionHead ix = [(headOf ix).1] ++ littleEndian 1 (headOf ix).2.1 ++ littleEndian 2 (headOf ix).2.2 := by
  simp [writeInstructionHead, headOf, littleEndian_one]

theorem readTails_iff (heads : List InstructionHead) (b : Bytes) (l : List Instruction) (rest : Bytes) :
    readInstructionTails heads b = .ok (l, rest) ↔ l.map headOf = heads ∧ b = l.flatMap writeInstructionTail ++ rest := by
  induction heads generalizing b l rest with
  | nil => cases l <;> simp [readInstructionTails]
  | cons h heads ih =>
    obtain ⟨p, n, k⟩ := h
    simp only [readInstructionTails, bind_ok, Prod.exists, reads_bytes _ _ _ _, ih, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨as, _, ⟨rfl, rfl⟩, d, _, ⟨rfl, rfl⟩, more, _, ⟨rfl, rfl⟩, rfl, rfl⟩
      simp [headOf, writeInstructionTail]
    · rintro ⟨h, rfl⟩
      cases l with
      | nil => simp at h
      | cons ix l =>
        simp only [List.map_cons, List.cons.injEq, headOf, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
        exact ⟨ix.accounts, _, ⟨rfl, by simp only [List.flatMap_cons, writeInstructionTail, List.append_assoc, id]⟩, ix.data, _,
          ⟨rfl, rfl⟩, l, _, ⟨rfl, rfl⟩, rfl, rfl⟩

/-! ## Messages -/

/-- What the reading itself forces. -/
structure Shaped (m : Message) : Prop where
  keys : m.keys.length < 65536 ∧ ∀ k ∈ m.keys, k.length = 32
  blockhash : m.blockhash.length = 32
  instructions : m.instructions.length < 65536 ∧ ∀ ix ∈ m.instructions, GoodInstruction ix
  lookups : m.lookups.length < 65536 ∧ ∀ l ∈ m.lookups, GoodLookup l
  legacy : m.version = .legacy → m.lookups = [] ∧ m.header.signers.toNat < 128
  v1 : ∀ c, m.version = .v1 c → m.lookups = [] ∧ m.keys.length < 256 ∧ m.instructions.length < 256 ∧
    ∀ ix ∈ m.instructions, ix.accounts.length < 256

theorem reads_bodyLegacy (b : Bytes) (m : Message) (rest : Bytes) (small : ∀ x ∈ b.head?, x.toNat < 128) :
    readBody .legacy b = .ok (m, rest) ↔ Shaped m ∧ m.version = .legacy ∧ b = writeBody m ++ rest := by
  simp only [readBody, bind_ok, Prod.exists, reads_header _ _ _, reads_list (reads_bytes 32) _ _ _, reads_bytes _ _ _ _,
    reads_list reads_instruction _ _ _, Except.ok.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨h, _, ⟨-, rfl⟩, ks, _, ⟨hk, rfl⟩, bh, _, ⟨hb, rfl⟩, is, _, ⟨hi, rfl⟩, rfl, rfl⟩
    refine ⟨⟨hk, hb, hi, by simp, fun _ => ⟨rfl, ?_⟩, by simp⟩, rfl, by simp [writeBody]⟩
    simpa using small
  · rintro ⟨hs, hv, rfl⟩
    refine ⟨m.header, _, ⟨trivial, by simp only [writeBody, List.append_assoc, id]⟩, m.keys, _, ⟨hs.keys, rfl⟩, m.blockhash, _,
      ⟨hs.blockhash, rfl⟩, m.instructions, _, ⟨hs.instructions, rfl⟩, ?_, rfl⟩
    have := (hs.legacy hv).1
    cases m; simp_all

theorem reads_bodyV0 (b : Bytes) (m : Message) (rest : Bytes) :
    readBody .v0 b = .ok (m, rest) ↔
      Shaped m ∧ m.version = .v0 ∧ b = writeBody m ++ writeList writeLookup m.lookups ++ rest := by
  simp only [readBody, bind_ok, Prod.exists, reads_header _ _ _, reads_list (reads_bytes 32) _ _ _, reads_bytes _ _ _ _,
    reads_list reads_instruction _ _ _, reads_list reads_lookup _ _ _, Except.ok.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨h, _, ⟨-, rfl⟩, ks, _, ⟨hk, rfl⟩, bh, _, ⟨hb, rfl⟩, is, _, ⟨hi, rfl⟩, ls, _, ⟨hl, rfl⟩, rfl, rfl⟩
    exact ⟨⟨hk, hb, hi, hl, by simp, by simp⟩, rfl, by simp [writeBody]⟩
  · rintro ⟨hs, hv, rfl⟩
    refine ⟨m.header, _, ⟨trivial, by simp only [writeBody, List.append_assoc, id]⟩, m.keys, _, ⟨hs.keys, rfl⟩, m.blockhash, _,
      ⟨hs.blockhash, rfl⟩, m.instructions, _, ⟨hs.instructions, rfl⟩, m.lookups, _, ⟨hs.lookups, rfl⟩, ?_, rfl⟩
    cases m; simp_all

theorem reads_bodyV1 (b : Bytes) (m : Message) (rest : Bytes) :
    readBodyV1 b = .ok (m, rest) ↔ Shaped m ∧ ∃ c, m.version = .v1 c ∧ b = writeBodyV1 c m ++ rest := by
  have heads : ∀ l : List Instruction, l.flatMap writeInstructionHead = (l.map headOf).flatMap
      fun h => [h.1] ++ littleEndian 1 h.2.1 ++ littleEndian 2 h.2.2 := fun l => by
    rw [List.flatMap_map]; exact congrArg (l.flatMap ·) (funext writeHead_eq)
  have e : ∀ c, writeBodyV1 c m ++ rest = [m.header.signers, m.header.readOnlySigners, m.header.readOnlyOthers] ++
      (littleEndian 4 c.mask ++ (id m.blockhash ++ (littleEndian 1 m.instructions.length ++ (littleEndian 1 m.keys.length ++
        (m.keys.flatMap id ++ (writeConfig c ++ ((m.instructions.map headOf).flatMap
          (fun h => [h.1] ++ littleEndian 1 h.2.1 ++ littleEndian 2 h.2.2) ++
            (m.instructions.flatMap writeInstructionTail ++ rest)))))))) := fun c => by
    rw [← heads]; simp [writeBodyV1, littleEndian_one]
  simp only [readBodyV1, bind_ok, Prod.exists, reads_header _ _ _, reads_number _ _ _ _, reads_bytes _ _ _ _,
    reads_many (reads_bytes 32) _ _ _ _, readConfig_iff, reads_many reads_head _ _ _ _, readTails_iff, Except.ok.injEq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨h, _, ⟨-, rfl⟩, mask, _, ⟨-, rfl⟩, bh, _, ⟨hb, rfl⟩, n, _, ⟨hn, rfl⟩, k, _, ⟨hk, rfl⟩, ks, _, ⟨⟨rfl, hks⟩, rfl⟩, c,
      _, ⟨rfl, rfl⟩, hs, _, ⟨⟨rfl, hhs⟩, rfl⟩, is, _, ⟨rfl, rfl⟩, rfl, rfl⟩
    simp only [List.length_map, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, headOf] at hn hhs
    refine ⟨⟨⟨by simp only; omega, hks⟩, hb, ⟨by simp only; omega, fun ix hi => ⟨by have := hhs ix hi; omega, (hhs ix hi).2⟩⟩, by simp, by simp,
      fun _ _ => ⟨rfl, by simp only; omega, by simp only; omega, fun ix hi => (hhs ix hi).1⟩⟩, c, rfl, ?_⟩
    rw [e c, List.length_map]
  · rintro ⟨hs, c, hv, rfl⟩
    obtain ⟨v1, v2, v3, v4⟩ := hs.v1 c hv
    refine ⟨m.header, _, ⟨trivial, e c⟩, c.mask, _, ⟨?_, rfl⟩, m.blockhash, _,
      ⟨hs.blockhash, rfl⟩, m.instructions.length, _, ⟨by omega, rfl⟩, m.keys.length, _, ⟨by omega, rfl⟩, m.keys, _,
      ⟨⟨rfl, hs.keys.2⟩, rfl⟩, c, _, ⟨rfl, rfl⟩, m.instructions.map headOf, _, ⟨⟨by simp, ?_⟩, rfl⟩,
      m.instructions, _, ⟨rfl, rfl⟩, ?_, rfl⟩
    · simp only [Config.mask]; repeat' split
      all_goals decide
    · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, headOf]
      exact fun ix hi => ⟨v4 ix hi, (hs.instructions.2 ix hi).2⟩
    · cases m; simp_all

theorem reads_message : Reads readMessage serialize Shaped := by
  intro b m rest
  unfold readMessage serialize
  cases b with
  | nil => cases h : m.version <;> simp [writeBody]
  | cons x b =>
    simp only
    split
    · rename_i hx
      rw [reads_bodyLegacy _ _ _ (by simpa using hx)]
      constructor
      · rintro ⟨hs, hv, h⟩; exact ⟨hs, by rw [hv]; exact h⟩
      · rintro ⟨hs, h⟩
        cases hv : m.version with
        | legacy => rw [hv] at h; exact ⟨hs, rfl, h⟩
        | v0 => rw [hv] at h; simp at h; rw [h.1] at hx; simp at hx
        | v1 c => rw [hv] at h; simp at h; rw [h.1] at hx; simp at hx
    split
    · rename_i hx hx'
      rw [reads_bodyV0]
      have e : x = 128 := UInt8.toNat_inj.1 (by simpa using hx')
      constructor
      · rintro ⟨hs, hv, h⟩; exact ⟨hs, by rw [hv, h, e]; simp⟩
      · rintro ⟨hs, h⟩
        cases hv : m.version with
        | legacy =>
          rw [hv] at h; simp [writeBody] at h
          have := (hs.legacy hv).2
          rw [← h.1] at this; omega
        | v0 => rw [hv] at h; simp at h; exact ⟨hs, rfl, by simpa using h.2⟩
        | v1 c => rw [hv] at h; simp at h; rw [h.1] at hx'; simp at hx'
    split
    · rename_i hx hx' hx''
      rw [reads_bodyV1]
      have e : x = 129 := UInt8.toNat_inj.1 (by simpa using hx'')
      constructor
      · rintro ⟨hs, c, hv, h⟩; exact ⟨hs, by rw [hv, h, e]; simp⟩
      · rintro ⟨hs, h⟩
        cases hv : m.version with
        | legacy =>
          rw [hv] at h; simp [writeBody] at h
          have := (hs.legacy hv).2
          rw [← h.1] at this; omega
        | v0 => rw [hv] at h; simp at h; rw [h.1] at hx'; simp at hx'
        | v1 c => rw [hv] at h; simp at h; exact ⟨hs, c, rfl, by simpa using h.2⟩
    · rename_i hx hx' hx''
      simp only [reduceCtorEq, false_iff]
      rintro ⟨hs, h⟩
      cases hv : m.version with
      | legacy =>
        rw [hv] at h; simp [writeBody] at h
        have := (hs.legacy hv).2
        rw [← h.1] at this; omega
      | v0 => rw [hv] at h; simp at h; rw [h.1] at hx'; simp at hx'
      | v1 c => rw [hv] at h; simp at h; rw [h.1] at hx''; simp at hx''

/-! ## Lengths that fit -/

theorem length_flatMap_ge {α : Type} (write : α → Bytes) (l : List α) (h : ∀ a ∈ l, 1 ≤ (write a).length) :
    l.length ≤ (l.flatMap write).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih fun a ha => h a (by simp [ha])
    simp only [List.length_cons, List.flatMap_cons, List.length_append]; omega

theorem length_flatMap_mem {α : Type} (write : α → Bytes) (l : List α) (a : α) (h : a ∈ l) :
    (write a).length ≤ (l.flatMap write).length := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem length_keys (l : List Bytes) (h : ∀ k ∈ l, k.length = 32) : (l.flatMap id).length = 32 * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih fun a ha => h a (by simp [ha])
    simp only [List.flatMap_cons, List.length_append, List.length_cons, id]; omega

theorem WellFormed.fits {m : Message} (h : WellFormed m) :
    64 * m.header.signers.toNat + (serialize m).length ≤ 4096 ∧
    ((∀ c, m.version ≠ .v1 c) → 1 + 64 * m.header.signers.toNat + (serialize m).length ≤ 1232) := by
  have size := h.size
  cases hv : m.version <;> simp only [hv, Version.countSize, Version.maxSize, maxSize, maxSizeV1] at size <;> simp <;> omega

theorem WellFormed.shaped {m : Message} (h : WellFormed m) : Shaped m := by
  obtain ⟨size, size'⟩ := h.fits
  have k1 := length_flatMap_ge id m.keys (fun k hk => by simp [h.keySizes k hk])
  cases hv : m.version with
  | v1 c =>
    obtain ⟨c1, c2⟩ := h.v1Counts c hv
    simp only [serialize, hv, writeBodyV1, List.length_append, List.length_cons] at size
    have k32 := length_keys _ h.keySizes
    refine ⟨⟨by omega, h.keySizes⟩, h.blockhashSize, ⟨by omega, fun ix hx => ⟨by have := c2 ix hx; omega, ?_⟩⟩,
      by simp [h.v1NoLookups c hv], by simp [hv], fun _ _ => ⟨h.v1NoLookups c hv, by omega, c1, c2⟩⟩
    have := length_flatMap_mem writeInstructionTail _ _ hx
    simp only [writeInstructionTail, List.length_append] at this
    omega
  | _ =>
    all_goals
      have size := size' (by simp [hv])
      have h1 : (writeBody m).length ≤ (serialize m).length := by
        unfold serialize; rw [hv]; simp <;> omega
      have h2 : m.version = .v0 → (writeList writeLookup m.lookups).length ≤ (serialize m).length := by
        intro hv; unfold serialize; rw [hv]; simp; omega
      simp only [writeBody, writeList, List.length_append] at h1 h2
      have i1 := length_flatMap_ge writeInstruction m.instructions (fun k hk => by simp [writeInstruction])
      refine ⟨⟨by omega, h.keySizes⟩, h.blockhashSize, ⟨by omega, fun ix hx => ?_⟩, ?_,
        fun hv => ⟨h.legacyNoLookups hv, by omega⟩, by simp [hv]⟩
      · have := length_flatMap_mem writeInstruction _ _ hx
        simp only [writeInstruction, writeBytes, List.length_append] at this
        exact ⟨by omega, by omega⟩
      · first
        | simp [h.legacyNoLookups hv]; done
        | have h2 := h2 hv
          have l1 := length_flatMap_ge writeLookup m.lookups (fun k hk => by simp [writeLookup, h.tableSizes k hk]; omega)
          refine ⟨by omega, fun l hl => ?_⟩
          have := length_flatMap_mem writeLookup _ _ hl
          simp only [writeLookup, writeBytes, List.length_append] at this
          exact ⟨h.tableSizes l hl, by omega, by omega⟩

/-- The first byte tells the version. -/
theorem serialize_head {m : Message} (h : Shaped m) :
    ((serialize m).headD 0).toNat = 129 ↔ ∃ c, m.version = .v1 c := by
  cases hv : m.version with
  | legacy =>
    have := (h.legacy hv).2
    simp [serialize, hv, writeBody]; omega
  | v0 => simp [serialize, hv]
  | v1 c => simp [serialize, hv]

/-! ## The claims -/

theorem check_ok (m : Message) (u : Unit) : check m = .ok u ↔
    m.header.readOnlySigners.toNat < m.header.signers.toNat ∧
    m.header.signers.toNat + m.header.readOnlyOthers.toNat ≤ m.keys.length ∧ m.keys.Nodup ∧
    (∀ l ∈ m.lookups, 0 < l.writable.length + l.readOnly.length) ∧ m.accountCount ≤ 256 ∧
    (∀ ix ∈ m.instructions, 0 < ix.program.toNat ∧ ix.program.toNat < m.keys.length) ∧
    (∀ ix ∈ m.instructions, ∀ i ∈ ix.accounts, i.toNat < m.accountCount) := by
  simp only [check, bind_ok, need_ok, exists_and_left, exists_const, List.all_eq_true, decide_eq_true_eq]

theorem parse_iff (b : Bytes) (m : Message) : parse b = .ok m ↔ WellFormed m ∧ serialize m = b := by
  simp only [parse, bind_ok, need_ok, check_ok, Prod.exists, reads_message _ _ _, Except.ok.injEq, exists_and_left, exists_const]
  constructor
  · rintro ⟨-, m, rest, ⟨hs, rfl⟩, rfl, ⟨c1, c2, c3, c4, c5, c6, c7⟩, c8, rfl⟩
    exact ⟨⟨hs.keys.2, hs.blockhash, fun l hl => (hs.lookups.2 l hl).1, fun hv => (hs.legacy hv).1, fun c hv => (hs.v1 c hv).1,
      fun c hv => (hs.v1 c hv).2.2, c1, c2, c3, c4, c5, c6, c7, by simpa using c8⟩, by simp⟩
  · rintro ⟨h, rfl⟩
    refine ⟨?_, m, [], ⟨h.shaped, by simp⟩, rfl, ⟨h.payer, h.headerFits, h.noDuplicates, h.lookupsUsed, h.accountLimit,
      h.programs, h.accountsExist⟩, h.size, rfl⟩
    obtain ⟨f1, f2⟩ := h.fits
    unfold limit
    split
    · simp only [maxSizeV1]; omega
    · rename_i hn
      have := f2 fun c hv => hn ((serialize_head h.shaped).2 ⟨c, hv⟩)
      simp only [maxSize]; omega

theorem readsBack : ReadsBack := fun m h => (parse_iff _ m).2 ⟨h, rfl⟩

theorem readsExactly : ReadsExactly := fun b m h => (parse_iff b m).1 h

theorem oneByteString : OneByteString := fun b b' m h h' =>
  ((parse_iff b m).1 h).2.symm.trans ((parse_iff b' m).1 h').2

theorem writeLength_small {n : Nat} (h : n < 128) : (writeLength n).length = 1 := by
  simp [writeLength, h]

theorem length_signatures (l : List Bytes) (h : ∀ s ∈ l, s.length = 64) : (l.flatMap id).length = 64 * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih fun a ha => h a (by simp [ha])
    simp only [List.flatMap_cons, List.length_append, List.length_cons, id]; omega

theorem parseTransactionV1_iff (b : Bytes) (hb : (b.headD 0).toNat = 129) (t : Transaction) :
    parseTransactionV1 b = .ok t ↔ WellFormedTransaction t ∧ serializeTransaction t = b := by
  simp only [parseTransactionV1, bind_ok, need_ok, check_ok, Prod.exists, reads_message _ _ _, reads_many (reads_bytes 64) _ _ _ _,
    Except.ok.injEq, exists_and_left, exists_const]
  constructor
  · rintro ⟨h1, m, _, ⟨hs, rfl⟩, sigs, rest, ⟨⟨h2, h3⟩, rfl⟩, rfl, ⟨c1, c2, c3, c4, c5, c6, c7⟩, rfl⟩
    have : ∃ c, m.version = .v1 c := by
      rw [← serialize_head hs, ← hb]
      cases hm : serialize m with
      | nil =>
        exfalso
        cases hv : m.version <;> simp [serialize, hv, writeBody] at hm
      | cons x l => simp
    obtain ⟨c, hv⟩ := this
    have len := length_signatures sigs h3
    refine ⟨⟨⟨hs.keys.2, hs.blockhash, fun l hl => (hs.lookups.2 l hl).1, fun hv => (hs.legacy hv).1, fun c hv => (hs.v1 c hv).1,
      fun c hv => (hs.v1 c hv).2.2, c1, c2, c3, c4, c5, c6, c7, ?_⟩, h3, h2⟩, by simp [serializeTransaction, hv]⟩
    simp only [hv, Version.countSize, Version.maxSize]
    simp only [List.length_append, List.length_nil] at h1
    omega
  · rintro ⟨h, rfl⟩
    have hs := h.message.shaped
    have count := h.signatureCount
    have len := length_signatures _ h.signatureSizes
    have hv : ∃ c, t.message.version = .v1 c := by
      cases hv : t.message.version with
      | v1 c => exact ⟨c, rfl⟩
      | _ =>
        all_goals
          have size := h.message.fits.2 (by simp [hv])
          have small : t.signatures.length < 128 := by omega
          simp [serializeTransaction, hv, writeList, writeLength, small] at hb
          omega
    obtain ⟨c, hv⟩ := hv
    have fits := h.message.fits.1
    refine ⟨?_, t.message, t.signatures.flatMap id, ⟨hs, by simp [serializeTransaction, hv]⟩, t.signatures, [],
      ⟨⟨count, h.signatureSizes⟩, by simp⟩, rfl, ⟨h.message.payer, h.message.headerFits, h.message.noDuplicates,
        h.message.lookupsUsed, h.message.accountLimit, h.message.programs, h.message.accountsExist⟩, rfl⟩
    simp only [serializeTransaction, hv, List.length_append, len, maxSizeV1]; omega

theorem parseTransaction_iff (b : Bytes) (t : Transaction) :
    parseTransaction b = .ok t ↔ WellFormedTransaction t ∧ serializeTransaction t = b := by
  unfold parseTransaction
  split
  · rename_i hb; exact parseTransactionV1_iff b hb t
  rename_i hb
  simp only [bind_ok, need_ok, Prod.exists, reads_list (reads_bytes 64) _ _ _, parse_iff, Except.ok.injEq,
    exists_and_left, exists_const]
  constructor
  · rintro ⟨-, -, sigs, rest, ⟨⟨h1, h2⟩, rfl⟩, hr, m, ⟨hm, rfl⟩, h3, rfl⟩
    refine ⟨⟨hm, h2, h3⟩, ?_⟩
    cases hv : m.version with
    | v1 c => exact absurd ((serialize_head hm.shaped).2 ⟨c, hv⟩) hr
    | _ => all_goals simp [serializeTransaction, hv]
  · rintro ⟨h, rfl⟩
    have count := h.signatureCount
    have hv : ∀ c, t.message.version ≠ .v1 c := fun c hv => hb (by simp [serializeTransaction, serialize, hv])
    have size := h.message.fits.2 hv
    have e : serializeTransaction t = writeList id t.signatures ++ serialize t.message := by
      cases hv' : t.message.version with
      | v1 c => exact absurd hv' (hv c)
      | _ => all_goals simp [serializeTransaction, hv']
    rw [e]
    refine ⟨?_, ?_, t.signatures, serialize t.message, ⟨⟨by omega, h.signatureSizes⟩, rfl⟩,
      fun hr => ?_, t.message, ⟨h.message, rfl⟩, count, rfl⟩
    · have small : t.signatures.length < 128 := by omega
      have : (UInt8.ofNat t.signatures.length).toNat = t.signatures.length := by simp; omega
      simp [writeList, writeLength, small, this]
    · simp only [writeList, List.length_append, length_signatures _ h.signatureSizes, maxSize]
      rw [writeLength_small (by omega)]; omega
    · obtain ⟨c, hc⟩ := (serialize_head h.message.shaped).1 hr
      exact hv c hc

theorem transactionReadsBack : TransactionReadsBack := fun t h => (parseTransaction_iff _ t).2 ⟨h, rfl⟩

theorem transactionReadsExactly : TransactionReadsExactly := fun b t h => (parseTransaction_iff b t).1 h

theorem sizeLimit : SizeLimit := by
  intro b t h
  obtain ⟨hw, rfl⟩ := (parseTransaction_iff b t).1 h
  have fits := hw.message.fits
  have count := hw.signatureCount
  have len := length_signatures _ hw.signatureSizes
  cases hv : t.message.version with
  | v1 c => simp only [serializeTransaction, hv, List.length_append, len]; omega
  | _ =>
    all_goals
      have size := fits.2 (by simp [hv])
      simp only [serializeTransaction, hv, writeList, List.length_append, len]
      rw [writeLength_small (by omega)]; omega

end TxReader
