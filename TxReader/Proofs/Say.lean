import TxReader.Proofs.Accounts

/-!
# TxReader.Proofs.Say

The claims `d`: a line for every instruction, and what a line says is what the bytes say.
-/

set_option autoImplicit false

namespace TxReader

/-! ## Numbers in bytes -/

theorem u64At_data (a c : Bytes) (n : Nat) (hn : a.length = n) (v : UInt64) :
    u64At (a ++ (littleEndian 8 v.toNat ++ c)) n = v := by
  have h := v.toNat_lt
  subst hn
  rw [u64At, List.drop_left, List.take_left' (littleEndian_length _ _), ofLittleEndian_littleEndian _ _ (by omega)]
  simp

theorem u32At_data (a : Bytes) (n : Nat) (hn : a.length = n) (v : UInt32) :
    u32At (a ++ littleEndian 4 v.toNat) n = v := by
  have h := v.toNat_lt
  subst hn
  rw [u32At, List.drop_left, List.take_of_length_le (by simp [littleEndian_length]), ofLittleEndian_littleEndian _ _ (by omega)]
  simp

/-! ## The settings of version 1 -/

theorem u32At_data' (a c : Bytes) (n : Nat) (hn : a.length = n) (v : UInt32) :
    u32At (a ++ (littleEndian 4 v.toNat ++ c)) n = v := by
  have h := v.toNat_lt
  subst hn
  rw [u32At, List.drop_left, List.take_left' (littleEndian_length _ _), ofLittleEndian_littleEndian _ _ (by omega)]
  simp

theorem mask_bytes (c : Config) (m : Message) :
    ofLittleEndian (((129 :: writeBodyV1 c m).drop 4).take 4) = c.mask := by
  have : c.mask < 256 ^ 4 := by simp only [Config.mask]; repeat' split
                                all_goals decide
  simp only [writeBodyV1, List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
  rw [List.take_left' (littleEndian_length _ _), ofLittleEndian_littleEndian _ _ this]

theorem settingsFromBytes : SettingsFromBytes := by
  intro b m c hb hv
  obtain ⟨h, rfl⟩ := readsExactly b m hb
  have keys : (m.keys.flatMap id).length = 32 * m.keys.length := length_keys _ h.keySizes
  have e : serialize m = 129 :: writeBodyV1 c m := by simp only [serialize, hv]
  have values : ∃ tail, (serialize m).drop (42 + 32 * m.keys.length) = writeConfig c ++ tail := by
    refine ⟨m.instructions.flatMap writeInstructionHead ++ m.instructions.flatMap writeInstructionTail, ?_⟩
    have : serialize m = (129 :: ([m.header.signers, m.header.readOnlySigners, m.header.readOnlyOthers]
        ++ littleEndian 4 c.mask ++ m.blockhash ++ [UInt8.ofNat m.instructions.length, UInt8.ofNat m.keys.length]
        ++ m.keys.flatMap id)) ++ (writeConfig c ++
          (m.instructions.flatMap writeInstructionHead ++ m.instructions.flatMap writeInstructionTail)) := by
      rw [e]; simp [writeBodyV1]
    rw [this]
    refine List.drop_left' ?_
    simp only [List.length_cons, List.length_append, List.length_nil, littleEndian_length, h.blockhashSize, keys]
    omega
  obtain ⟨tail, values⟩ := values
  simp only [values]
  rw [e, mask_bytes]
  obtain ⟨f, u, d, w⟩ := c
  have f0 := fun (v : UInt64) (t : Bytes) => u64At_data [] t 0 rfl v
  have u0 := fun (v : UInt32) (t : Bytes) => u32At_data' [] t 0 rfl v
  have u1 := fun (x : UInt32) (v : UInt32) (t : Bytes) =>
    u32At_data' (littleEndian 4 x.toNat) t 4 (littleEndian_length _ _) v
  have u1' := fun (x : UInt64) (v : UInt32) (t : Bytes) =>
    u32At_data' (littleEndian 8 x.toNat) t 8 (littleEndian_length _ _) v
  have u2 := fun (x y : UInt32) (v : UInt32) (t : Bytes) =>
    u32At_data' (littleEndian 4 x.toNat ++ littleEndian 4 y.toNat) t 8 (by simp [littleEndian_length]) v
  have u2' := fun (x : UInt64) (y : UInt32) (v : UInt32) (t : Bytes) =>
    u32At_data' (littleEndian 8 x.toNat ++ littleEndian 4 y.toNat) t 12 (by simp [littleEndian_length]) v
  have u3' := fun (x : UInt64) (y z : UInt32) (v : UInt32) (t : Bytes) =>
    u32At_data' (littleEndian 8 x.toNat ++ littleEndian 4 y.toNat ++ littleEndian 4 z.toNat) t 16
      (by simp [littleEndian_length]) v
  simp only [List.nil_append, List.append_assoc] at f0 u0 u1 u1' u2 u2' u3'
  cases f <;> cases u <;> cases d <;> cases w <;>
    simp [Config.mask, writeConfig, writeOption, f0, u0, u1, u1', u2, u2', u3']

theorem unknownSettingsRefused : UnknownSettingsRefused := by
  intro b hb mask hm
  have v1 : ∀ m : Message, Shaped m → (serialize m).head? = some 129 → ∃ c, m.version = .v1 c := by
    intro m hs h
    rw [← serialize_head hs]
    cases hl : serialize m <;> simp_all
  constructor
  · intro m h
    obtain ⟨hw, e⟩ := readsExactly b m h
    obtain ⟨c, hv⟩ := v1 m hw.shaped (e ▸ hb)
    obtain ⟨-, h1, h2, -⟩ := settingsFromBytes b m c h hv
    omega
  · intro t h
    obtain ⟨hw, e⟩ := transactionReadsExactly b t h
    have hv : ∃ c, t.message.version = .v1 c := by
      have small : t.signatures.length < 128 := by
        have := hw.message.fits.1; have := hw.signatureCount; omega
      cases hv : t.message.version with
      | v1 c => exact ⟨c, rfl⟩
      | _ =>
        all_goals
          rw [← e] at hb
          simp [serializeTransaction, hv, writeList, writeLength, small] at hb
          have := congrArg UInt8.toNat hb
          simp at this
          omega
    obtain ⟨c, hv⟩ := hv
    obtain ⟨-, h1, h2, -⟩ := settingsFromBytes _ t.message c (readsBack _ hw.message) hv
    have same : mask = ofLittleEndian (((serialize t.message).drop 4).take 4) := by
      show ofLittleEndian ((b.drop 4).take 4) = _
      rw [← e]
      simp only [serializeTransaction, serialize, hv, mask_bytes]
      have : c.mask < 256 ^ 4 := by simp only [Config.mask]; repeat' split
                                    all_goals decide
      simp only [writeBodyV1, List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
      rw [List.take_left' (littleEndian_length _ _), ofLittleEndian_littleEndian _ _ this]
    omega

/-! ## The guess is right for every action -/

theorem tokenKey (p : TokenProgram) : tokenProgram? p.key = some p ∧ p.key ≠ systemProgram ∧ p.key ≠ computeBudgetProgram ∧
    p.key ≠ associatedTokenProgram := by
  cases p <;> decide

theorem authority_code (k : Authority) : authority? k.code = some k := by
  cases k <;> decide

theorem otherPrograms : computeBudgetProgram ≠ systemProgram ∧ associatedTokenProgram ≠ systemProgram ∧
    associatedTokenProgram ≠ computeBudgetProgram := by decide

theorem guess_action (a : Action) (h : a.sizes = true) : guess a.program a.data a.keys = some a := by
  obtain ⟨o1, o2, o3⟩ := otherPrograms
  have u64a : ∀ (x : UInt8) (v : UInt64), u64At (x :: littleEndian 8 v.toNat) 1 = v := fun x v => by
    simpa using u64At_data [x] [] 1 rfl v
  have u32a : ∀ (x : UInt8) (v : UInt32), u32At (x :: littleEndian 4 v.toNat) 1 = v := fun x v =>
    u32At_data [x] 1 rfl v
  cases a with
  | sendSol s r v =>
    have := u64At_data [2, 0, 0, 0] [] 4 rfl v
    rw [List.append_nil] at this
    simpa [guess, Action.program, Action.keys, Action.data] using this
  | sendToken p s r o v =>
    obtain ⟨t1, t2, t3, t4⟩ := tokenKey p
    simp [guess, guessToken, Action.program, Action.keys, Action.data, t1, t2, t3, t4, u64a]
  | sendTokenChecked p s m r o v d =>
    obtain ⟨t1, t2, t3, t4⟩ := tokenKey p
    have := u64At_data [12] [d] 1 rfl v
    simp only [List.cons_append, List.nil_append] at this
    have last : (12 :: (littleEndian 8 v.toNat ++ [d])).getLast? = some d := by
      rw [← List.cons_append]; exact List.getLast?_concat
    simp [guess, guessToken, Action.program, Action.keys, Action.data, t1, t2, t3, t4, this, List.getLastD_eq_getLast?, last]
  | approve p s r o v =>
    obtain ⟨t1, t2, t3, t4⟩ := tokenKey p
    simp [guess, guessToken, Action.program, Action.keys, Action.data, t1, t2, t3, t4, u64a]
  | setAuthority p t c k n =>
    obtain ⟨t1, t2, t3, t4⟩ := tokenKey p
    cases n with
    | none => simp [guess, guessToken, Action.program, Action.keys, Action.data, t1, t2, t3, t4, authority_code]
    | some n =>
      have : n ≠ [] := by rintro rfl; simp [Action.sizes] at h
      simp [guess, guessToken, Action.program, Action.keys, Action.data, t1, t2, t3, t4, authority_code]
  | closeAccount p t r o =>
    obtain ⟨t1, t2, t3, t4⟩ := tokenKey p
    simp [guess, guessToken, Action.program, Action.keys, Action.data, t1, t2, t3, t4]
  | createTokenAccount p how _ _ _ _ =>
    obtain ⟨t1, t2, t3, t4⟩ := tokenKey p
    cases how <;> simp [guess, Action.program, Action.keys, Action.data, Creation.data, t1, o2, o3]
  | computeUnitLimit v => simp [guess, Action.program, Action.data, o1, u32a]
  | computeUnitPrice v => simp [guess, Action.program, Action.data, o1, u64a]
  | heapSize v => simp [guess, Action.program, Action.data, o1, u32a]
  | loadedDataLimit v => simp [guess, Action.program, Action.data, o1, u32a]

/-- `readAction` answers exactly the action that these bytes are. -/
theorem readAction_iff (program data : Bytes) (keys : List Bytes) (a : Action) : readAction program data keys = some a ↔
    a.program = program ∧ a.keys = keys ∧ a.data = data ∧ a.sizes = true := by
  simp only [readAction, Option.filter_eq_some_iff, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · rintro ⟨rfl, rfl, rfl, h⟩
    exact ⟨guess_action a h, rfl, rfl, rfl, h⟩

theorem listedKeys_iff (l : List Account) (keys : List Bytes) :
    listedKeys l = some keys ↔ l.map (·.place) = keys.map .listed := by
  induction l generalizing keys with
  | nil => cases keys <;> simp [listedKeys]
  | cons x xs ih =>
    obtain ⟨p, s, w⟩ := x
    cases p <;> cases keys <;> simp [listedKeys, ih] <;> exact and_comm

/-! ## One instruction -/

theorem line_understood {m : Message} (h : WellFormed m) (ix : Instruction) (hix : ix ∈ m.instructions) (a : Action) :
    sayInstruction (accounts m) ix = .understood a ↔ Tells m ix (.understood a) := by
  have hp := (h.programs ix hix).2
  have hpick : (pick (accounts m) ix.program).place = .listed m.keys[ix.program.toNat] := by
    simp [pick, listed_get h _ _ (List.getElem?_eq_getElem hp)]
  have hkeys : ∀ keys : List Bytes, listedKeys (ix.accounts.map (pick (accounts m))) = some keys ↔
      ix.accounts.map (fun i => m.keys[i.toNat]?) = keys.map some := by
    intro keys
    rw [listedKeys_iff]
    have hall := h.accountsExist ix hix
    generalize ix.accounts = l at hall
    induction l generalizing keys with
    | nil => cases keys <;> simp
    | cons i l ih =>
      have hi := pick_get h i (hall i (by simp))
      cases keys with
      | nil => simp
      | cons k ks =>
        have := ih ks fun j hj => hall j (by simp [hj])
        simp only [List.map_cons, List.cons.injEq, this]
        refine and_congr_left fun _ => ⟨fun e => listed_position h _ _ _ hi e, fun e => ?_⟩
        rw [listed_get h _ _ e] at hi
        rw [← Option.some.inj hi]
  simp only [sayInstruction, hpick, Tells, List.getElem?_eq_getElem hp, Option.some.injEq]
  cases hl : listedKeys (ix.accounts.map (pick (accounts m))) with
  | none =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨-, e, -⟩
    rw [(hkeys _).2 e] at hl
    simp at hl
  | some keys =>
    have e := (hkeys keys).1 hl
    have : (ix.accounts.map (fun i => m.keys[i.toNat]?) = a.keys.map some) ↔ a.keys = keys := by
      rw [← hkeys, hl]; simp [eq_comm]
    rw [this]
    cases hr : readAction m.keys[ix.program.toNat] ix.data keys with
    | none =>
      simp only [hr, reduceCtorEq, false_iff]
      rintro ⟨e1, e2, e3, e4⟩
      rw [(readAction_iff _ _ _ a).2 ⟨e1.symm, e2, e3.symm, e4⟩] at hr
      simp at hr
    | some a' =>
      simp only [hr, Line.understood.injEq]
      constructor
      · rintro rfl
        obtain ⟨e1, e2, e3, e4⟩ := (readAction_iff _ _ _ _).1 hr
        exact ⟨e1.symm, e2, e3.symm, e4⟩
      · rintro ⟨e1, e2, e3, e4⟩
        rw [(readAction_iff _ _ _ a).2 ⟨e1.symm, e2, e3.symm, e4⟩] at hr
        exact (Option.some.inj hr).symm

theorem line_tells {m : Message} (h : WellFormed m) (ix : Instruction) (hix : ix ∈ m.instructions) :
    Tells m ix (sayInstruction (accounts m) ix) := by
  cases hl : sayInstruction (accounts m) ix with
  | understood a => exact (line_understood h ix hix a).1 hl
  | notUnderstood why p named data =>
    have hp := (h.programs ix hix).2
    simp only [sayInstruction] at hl
    split at hl
    · simp at hl
    simp only [Line.notUnderstood.injEq] at hl
    obtain ⟨-, rfl, rfl, rfl⟩ := hl
    refine ⟨pick_get h _ (by simp only [Message.accountCount]; omega), ?_, rfl⟩
    rw [List.map_map]
    exact List.map_congr_left fun i hi => pick_get h i (h.accountsExist ix hix i hi)

theorem say_line (m : Message) (i : Nat) :
    (say m).lines[i]? = m.instructions[i]?.map (sayInstruction (accounts m)) := by
  simp [say]

/-! ## The claims -/

theorem nothingHidden : NothingHidden := by
  intro b m hb
  have h := (readsExactly b m hb).1
  refine ⟨by simp [say], fun i ix hix => ⟨_, by rw [say_line, hix]; rfl, line_tells h ix (List.mem_of_getElem? hix)⟩⟩

theorem actionsUnderstood : ActionsUnderstood := by
  intro b m hb i ix a hix ht
  have h := (readsExactly b m hb).1
  rw [say_line, hix, Option.map_some, (line_understood h ix (List.mem_of_getElem? hix) a).2 ht]

theorem amount_bytes (a : Action) (start width amount : Nat) (h : a.amount? = some (start, width, amount)) :
    start + width ≤ a.data.length ∧ amount = ofLittleEndian ((a.data.drop start).take width) := by
  have n64 : ∀ v : UInt64, ofLittleEndian (littleEndian 8 v.toNat) = v.toNat := fun v =>
    ofLittleEndian_littleEndian _ _ (by have := v.toNat_lt; omega)
  have n32 : ∀ v : UInt32, ofLittleEndian (littleEndian 4 v.toNat) = v.toNat := fun v =>
    ofLittleEndian_littleEndian _ _ (by have := v.toNat_lt; omega)
  cases a <;> simp only [Action.amount?, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h <;>
    simp [Action.data, littleEndian_length, List.take_of_length_le, n64, n32]

theorem receiver_key (a : Action) (position : Nat) (key : Bytes) (h : a.receiver? = some (position, key)) :
    a.keys[position]? = some key := by
  cases a <;> simp only [Action.receiver?, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> rfl

theorem amountAndReceiver : AmountAndReceiver := by
  intro b m hb i ix a hix hl
  obtain ⟨line, h1, h2⟩ := (nothingHidden b m hb).2 i ix hix
  rw [hl] at h1
  obtain rfl := Option.some.inj h1
  obtain ⟨-, hk, hd, -⟩ := h2
  refine ⟨fun s w v h => hd ▸ amount_bytes a s w v h, fun p key h => ?_⟩
  have e := congrArg (·[p]?) hk
  simp only [List.getElem?_map, receiver_key a p key h, Option.map_some] at e
  cases hq : ix.accounts[p]? with
  | none => rw [hq] at e; simp at e
  | some q => rw [hq] at e; exact ⟨q, rfl, by simpa using e⟩

theorem summaryHonest : SummaryHonest := by
  intro m
  have : (say m).allUnderstood = (say m).lines.all (·.isUnderstood) := rfl
  rw [this, List.all_eq_false]
  constructor
  · rintro ⟨line, hl, hn⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hl
    cases line with
    | understood a => simp [Line.isUnderstood] at hn
    | notUnderstood why p named data => exact ⟨i, why, p, named, data, hi⟩
  · rintro ⟨i, why, p, named, data, h⟩
    exact ⟨_, List.mem_of_getElem? h, by simp [Line.isUnderstood]⟩

end TxReader
