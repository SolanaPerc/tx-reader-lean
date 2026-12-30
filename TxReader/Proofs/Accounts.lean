import TxReader.Proofs.Parse

/-!
# TxReader.Proofs.Accounts

The claims `c`: positions, signers and writable accounts.
-/

set_option autoImplicit false

namespace TxReader

theorem length_flatMap_map {α β γ : Type} (l : List α) (f : α → List β) (g : α → β → γ) :
    (l.flatMap fun a => (f a).map (g a)).length = (l.map fun a => (f a).length).sum := by
  induction l <;> simp_all

theorem accounts_length {m : Message} (h : WellFormed m) : (accounts m).length = m.accountCount := by
  have h1 := h.payer
  have h2 := h.headerFits
  simp only [accounts, List.length_append, List.length_map, length_flatMap_map, List.length_drop, List.length_take,
    Message.accountCount, Message.tableWritable, Message.tableReadOnly]
  omega

/-- The part of the account list that is written in the message. -/
def listedAccounts (m : Message) : List Account :=
  let s := m.header.signers.toNat
  let w := s - m.header.readOnlySigners.toNat
  let r := m.keys.length - m.header.readOnlyOthers.toNat
  (m.keys.take w).map (fun k => ⟨.listed k, true, true⟩)
    ++ ((m.keys.take s).drop w).map (fun k => ⟨.listed k, true, false⟩)
    ++ ((m.keys.take r).drop s).map (fun k => ⟨.listed k, false, true⟩)
    ++ (m.keys.drop r).map (fun k => ⟨.listed k, false, false⟩)

def tableAccountsW (m : Message) : List Account :=
  m.lookups.flatMap fun l => l.writable.map fun e => ⟨.inTable l.table e, false, true⟩

def tableAccountsR (m : Message) : List Account :=
  m.lookups.flatMap fun l => l.readOnly.map fun e => ⟨.inTable l.table e, false, false⟩

theorem accounts_split (m : Message) : accounts m = listedAccounts m ++ (tableAccountsW m ++ tableAccountsR m) := by
  simp only [accounts, listedAccounts, tableAccountsW, tableAccountsR, List.append_assoc]

theorem listedAccounts_length {m : Message} (h : WellFormed m) : (listedAccounts m).length = m.keys.length := by
  have h1 := h.payer
  have h2 := h.headerFits
  simp only [listedAccounts, List.length_append, List.length_map, List.length_drop, List.length_take]
  omega

theorem listed_get {m : Message} (h : WellFormed m) (i : Nat) (key : Bytes) (hk : m.keys[i]? = some key) :
    (accounts m)[i]? = some ⟨.listed key, decide (i < m.header.signers.toNat),
      decide (i < m.header.signers.toNat - m.header.readOnlySigners.toNat ∨
        (m.header.signers.toNat ≤ i ∧ i < m.keys.length - m.header.readOnlyOthers.toNat))⟩ := by
  have h1 := h.payer
  have h2 := h.headerFits
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  rw [accounts_split, List.getElem?_append_left (by rw [listedAccounts_length h]; exact hi)]
  simp only [listedAccounts]
  generalize m.header.signers.toNat = s at *
  generalize m.header.readOnlySigners.toNat = rs at *
  generalize m.header.readOnlyOthers.toNat = ro at *
  by_cases c1 : i < s - rs
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by simp; omega)]
    simp [c1, hk]
    omega
  by_cases c2 : i < s
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    have e : s - rs + (i - min (s - rs) m.keys.length) = i := by omega
    simp [List.getElem?_drop, e, c1, c2, hk]
    omega
  by_cases c3 : i < m.keys.length - ro
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_map, List.length_take, List.length_drop, List.getElem?_map,
      List.getElem?_drop, List.getElem?_take]
    have e : s + (i - (min (s - rs) m.keys.length + (min s m.keys.length - (s - rs)))) = i := by omega
    simp [e, c1, c2, c3, hk]
    omega
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_map, List.length_take, List.length_drop, List.getElem?_map,
      List.getElem?_drop]
    have e : m.keys.length - ro + (i - (min (s - rs) m.keys.length + (min s m.keys.length - (s - rs)) +
      (min (m.keys.length - ro) m.keys.length - s))) = i := by omega
    rw [e, hk]
    simp [c1, c2, c3]

theorem rolesListed : RolesListed := fun b m h i key hk => listed_get (readsExactly b m h).1 i key hk

theorem rolesTables : RolesTables := by
  intro b m hb
  have h := (readsExactly b m hb).1
  refine ⟨accounts_length h, fun i a hi ha => ?_, ?_⟩
  rotate_left
  · rw [accounts_split, List.drop_left' (listedAccounts_length h)]
    simp [tableAccountsW, tableAccountsR, List.map_flatMap, Function.comp_def]
  have lenW : (tableAccountsW m).length = m.tableWritable := by
    simp only [tableAccountsW, length_flatMap_map, Message.tableWritable]
  rw [accounts_split, List.getElem?_append_right (by rw [listedAccounts_length h]; exact hi), listedAccounts_length h] at ha
  by_cases c : i < m.keys.length + m.tableWritable
  · rw [List.getElem?_append_left (by omega)] at ha
    have := List.mem_of_getElem? ha
    simp only [tableAccountsW, List.mem_flatMap, List.mem_map] at this
    obtain ⟨l, hl, e, he, rfl⟩ := this
    exact ⟨rfl, by simp [c], l, hl, e, rfl, by simpa using he⟩
  · rw [List.getElem?_append_right (by omega)] at ha
    have := List.mem_of_getElem? ha
    simp only [tableAccountsR, List.mem_flatMap, List.mem_map] at this
    obtain ⟨l, hl, e, he, rfl⟩ := this
    exact ⟨rfl, by simp [c], l, hl, e, rfl, by simpa using he⟩

/-- Every position below the account count has an account, and `pick` finds it. -/
theorem pick_get {m : Message} (h : WellFormed m) (i : UInt8) (hi : i.toNat < m.accountCount) :
    (accounts m)[i.toNat]? = some (pick (accounts m) i) := by
  rw [← accounts_length h] at hi
  simp [pick, List.getElem?_eq_getElem hi]

theorem indexesExist : IndexesExist := by
  intro b m hb ix hix
  have h := (readsExactly b m hb).1
  obtain ⟨p1, p2⟩ := h.programs ix hix
  refine ⟨⟨m.keys[ix.program.toNat], p1, List.getElem?_eq_getElem p2, ?_⟩, fun i hi => pick_get h i (h.accountsExist ix hix i hi)⟩
  simp [pick, listed_get h _ _ (List.getElem?_eq_getElem p2)]

theorem listed_position {m : Message} (h : WellFormed m) (i : Nat) (x : Account) (key : Bytes)
    (hx : (accounts m)[i]? = some x) (hk : x.place = .listed key) : m.keys[i]? = some key := by
  by_cases c : i < m.keys.length
  · have := listed_get h i _ (List.getElem?_eq_getElem c)
    rw [hx] at this
    simp only [Option.some.injEq] at this
    rw [this] at hk
    simp only [Place.listed.injEq] at hk
    rw [List.getElem?_eq_getElem c, hk]
  · obtain ⟨-, -, l, -, e, he, -⟩ := (rolesTables _ m (readsBack m h)).2.1 i x (by omega) hx
    rw [hk] at he
    simp at he

theorem oneRole : OneRole := by
  intro b m hb i j x y key hi hj hx hy
  have h := (readsExactly b m hb).1
  have h1 := listed_position h i x key hi hx
  have h2 := listed_position h j y key hj hy
  exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 h1).1 h.noDuplicates).1 (h1.trans h2.symm)

theorem payerShown : PayerShown := by
  intro b m hb
  have h := (readsExactly b m hb).1
  have h1 := h.payer
  have h2 := h.headerFits
  have h3 : 0 < m.keys.length := by omega
  refine ⟨m.keys[0], by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h3], ?_⟩
  simp only [say, List.head?_eq_getElem?]
  rw [listed_get h 0 _ (List.getElem?_eq_getElem h3)]
  simp
  omega

theorem signersShown : SignersShown := by
  intro b m _
  have none : ∀ l : List Account, (∀ a ∈ l, a.signs = false) → l.filter (·.signs) = [] := fun l h =>
    List.filter_eq_nil_iff.2 fun a ha => by simp [h a ha]
  have all : ∀ l : List Account, (∀ a ∈ l, a.signs = true) → l.filter (·.signs) = l := fun l h =>
    List.filter_eq_self.2 h
  simp only [say, accounts, List.filter_append]
  have mapped : ∀ (l : List Bytes) (s w : Bool), ∀ a ∈ l.map (fun k => (⟨.listed k, s, w⟩ : Account)), a.signs = s :=
    fun l s w a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha; rfl
  have fromTables : ∀ (f : Lookup → List UInt8) (w : Bool),
      ∀ a ∈ m.lookups.flatMap (fun l => (f l).map fun e => (⟨.inTable l.table e, false, w⟩ : Account)), a.signs = false :=
    fun f w a ha => by
      simp only [List.mem_flatMap, List.mem_map] at ha
      obtain ⟨_, _, _, _, rfl⟩ := ha; rfl
  rw [all _ (mapped _ true true), all _ (mapped _ true false), none _ (mapped _ false true), none _ (mapped _ false false),
    none _ (fromTables (·.writable) true), none _ (fromTables (·.readOnly) false)]
  simp only [List.append_nil, List.map_append, List.map_map, Function.comp_def]
  rw [← List.map_append]
  have : (m.keys.take m.header.signers.toNat).take (m.header.signers.toNat - m.header.readOnlySigners.toNat) =
      m.keys.take (m.header.signers.toNat - m.header.readOnlySigners.toNat) := by
    rw [List.take_take, Nat.min_eq_left (Nat.sub_le _ _)]
  rw [← this, List.take_append_drop]

end TxReader
