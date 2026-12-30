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

/-- What the reading itself forces. -/
structure Shaped (m : Message) : Prop where
  keys : m.keys.length < 65536 ∧ ∀ k ∈ m.keys, k.length = 32
  blockhash : m.blockhash.length = 32
  instructions : m.instructions.length < 65536 ∧ ∀ ix ∈ m.instructions, GoodInstruction ix
  lookups : m.lookups.length < 65536 ∧ ∀ l ∈ m.lookups, GoodLookup l
  legacy : m.version = .legacy → m.lookups = [] ∧ m.header.signers.toNat < 128

theorem reads_bodyLegacy (b : Bytes) (m : Message) (rest : Bytes) (small : ∀ x ∈ b.head?, x.toNat < 128) :
    readBody .legacy b = .ok (m, rest) ↔ Shaped m ∧ m.version = .legacy ∧ b = writeBody m ++ rest := by
  simp only [readBody, bind_ok, Prod.exists, reads_header _ _ _, reads_list (reads_bytes 32) _ _ _, reads_bytes _ _ _ _,
    reads_list reads_instruction _ _ _, Except.ok.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨h, _, ⟨-, rfl⟩, ks, _, ⟨hk, rfl⟩, bh, _, ⟨hb, rfl⟩, is, _, ⟨hi, rfl⟩, rfl, rfl⟩
    refine ⟨⟨hk, hb, hi, by simp, fun _ => ⟨rfl, ?_⟩⟩, rfl, by simp [writeBody]⟩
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
    exact ⟨⟨hk, hb, hi, hl, by simp⟩, rfl, by simp [writeBody]⟩
  · rintro ⟨hs, hv, rfl⟩
    refine ⟨m.header, _, ⟨trivial, by simp only [writeBody, List.append_assoc, id]⟩, m.keys, _, ⟨hs.keys, rfl⟩, m.blockhash, _,
      ⟨hs.blockhash, rfl⟩, m.instructions, _, ⟨hs.instructions, rfl⟩, m.lookups, _, ⟨hs.lookups, rfl⟩, ?_, rfl⟩
    cases m; simp_all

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
    · rename_i hx hx'
      simp only [reduceCtorEq, false_iff]
      rintro ⟨hs, h⟩
      cases hv : m.version with
      | legacy =>
        rw [hv] at h; simp [writeBody] at h
        have := (hs.legacy hv).2
        rw [← h.1] at this; omega
      | v0 => rw [hv] at h; simp at h; rw [h.1] at hx'; simp at hx'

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

theorem WellFormed.shaped {m : Message} (h : WellFormed m) : Shaped m := by
  have size := h.size
  have h1 : (writeBody m).length ≤ (serialize m).length := by
    unfold serialize; split <;> simp <;> omega
  have h2 : m.version = .v0 → (writeList writeLookup m.lookups).length ≤ (serialize m).length := by
    intro hv; unfold serialize; rw [hv]; simp; omega
  simp only [writeBody, writeList, List.length_append] at h1 h2
  have k1 := length_flatMap_ge id m.keys (fun k hk => by simp [h.keySizes k hk])
  have i1 := length_flatMap_ge writeInstruction m.instructions (fun k hk => by simp [writeInstruction])
  simp only [maxSize] at size
  refine ⟨⟨by omega, h.keySizes⟩, h.blockhashSize, ⟨by omega, fun ix hx => ?_⟩, ?_, fun hv => ⟨h.legacyNoLookups hv, by omega⟩⟩
  · have := length_flatMap_mem writeInstruction _ _ hx
    simp only [writeInstruction, writeBytes, List.length_append] at this
    exact ⟨by omega, by omega⟩
  · cases hv : m.version with
    | legacy => simp [h.legacyNoLookups hv]
    | v0 =>
      have h2 := h2 hv
      have l1 := length_flatMap_ge writeLookup m.lookups (fun k hk => by simp [writeLookup, h.tableSizes k hk]; omega)
      refine ⟨by omega, fun l hl => ?_⟩
      have := length_flatMap_mem writeLookup _ _ hl
      simp only [writeLookup, writeBytes, List.length_append] at this
      exact ⟨h.tableSizes l hl, by omega, by omega⟩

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
    refine ⟨⟨hs.keys.2, hs.blockhash, fun l hl => (hs.lookups.2 l hl).1, fun hv => (hs.legacy hv).1, c1, c2, c3, c4, c5, c6, c7,
      by simpa using c8⟩, by simp⟩
  · rintro ⟨h, rfl⟩
    have := h.size
    exact ⟨by omega, m, [], ⟨h.shaped, by simp⟩, rfl, ⟨h.payer, h.headerFits, h.noDuplicates, h.lookupsUsed, h.accountLimit,
      h.programs, h.accountsExist⟩, h.size, rfl⟩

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

theorem parseTransaction_iff (b : Bytes) (t : Transaction) :
    parseTransaction b = .ok t ↔ WellFormedTransaction t ∧ serializeTransaction t = b := by
  simp only [parseTransaction, bind_ok, need_ok, Prod.exists, reads_list (reads_bytes 64) _ _ _, parse_iff, Except.ok.injEq,
    exists_and_left, exists_const]
  constructor
  · rintro ⟨-, -, sigs, rest, ⟨⟨h1, h2⟩, rfl⟩, m, ⟨hm, rfl⟩, h3, rfl⟩
    exact ⟨⟨hm, h2, h3⟩, rfl⟩
  · rintro ⟨h, rfl⟩
    have size := h.message.size
    have count := h.signatureCount
    simp only [maxSize] at size
    refine ⟨?_, ?_, t.signatures, serialize t.message, ⟨⟨by omega, h.signatureSizes⟩, rfl⟩, t.message, ⟨h.message, rfl⟩, count, rfl⟩
    · have small : t.signatures.length < 128 := by omega
      have : (UInt8.ofNat t.signatures.length).toNat = t.signatures.length := by simp; omega
      simp [serializeTransaction, writeList, writeLength, small, this]
    · simp only [serializeTransaction, writeList, List.length_append, length_signatures _ h.signatureSizes, maxSize]
      rw [writeLength_small (by omega)]; omega

theorem transactionReadsBack : TransactionReadsBack := fun t h => (parseTransaction_iff _ t).2 ⟨h, rfl⟩

theorem transactionReadsExactly : TransactionReadsExactly := fun b t h => (parseTransaction_iff b t).1 h

theorem sizeLimit : SizeLimit := by
  intro b t h
  simp only [parseTransaction, bind_ok, need_ok] at h
  obtain ⟨_, -, _, h, -⟩ := h
  exact h

end TxReader
