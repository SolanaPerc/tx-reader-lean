import TxReader.Proofs.Say

/-!
# TxReader.Proofs.Text

The first line of the text, the whole text, and the text of addresses.
-/

set_option autoImplicit false

namespace TxReader

theorem mem_split_flatten {α : Type} (f : Nat → Line → List α) (l : List Line) (i : Nat) (x : Line) (h : l[i]? = some x) :
    ∃ before after, (l.mapIdx f).flatten = before ++ f i x ++ after := by
  have hm : (l.mapIdx f)[i]? = some (f i x) := by simp [h]
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 hm
  refine ⟨((l.mapIdx f).take i).flatten, ((l.mapIdx f).drop (i + 1)).flatten, ?_⟩
  have split : l.mapIdx f = (l.mapIdx f).take i ++ f i x :: (l.mapIdx f).drop (i + 1) := by
    rw [← e, List.getElem_cons_drop, List.take_append_drop]
  conv => lhs; rw [split]
  simp

theorem textHonest : TextHonest := by
  intro m
  refine ⟨by simp [Screen.text, Screen.head], by decide, fun i line h => ?_⟩
  obtain ⟨before, after, e⟩ := mem_split_flatten (numbered m.version) _ _ _ h
  refine ⟨(say m).head ++ before, after, ?_⟩
  have : (say m).version = m.version := rfl
  simp only [Screen.text, this, e, List.append_assoc]

/-! ## The whole text -/

theorem wholeText : WholeText := by
  intro m
  have : (say m).version = m.version := rfl
  simp only [Screen.text, Screen.head, this]
  cases m.version <;> simp [Version.settings]

theorem ignoredMarked : IgnoredMarked := by
  intro m i a _
  refine ⟨rfl, ?_⟩
  cases hv : m.version <;> simp [Action.ignored]

/-! ## Addresses -/

def ofDigits58 (l : List Nat) (start : Nat) : Nat := l.foldl (fun n d => 58 * n + d) start

theorem ofDigits58_digits (steps v : Nat) (tail : List Nat) (h : v < 58 ^ steps) :
    ofDigits58 (digits58 steps v tail) 0 = ofDigits58 tail v := by
  induction steps generalizing v tail with
  | zero => simp at h; simp [digits58, h]
  | succ n ih =>
    unfold digits58
    split
    · rename_i hv; rw [hv]
    · rw [ih _ _ (by rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.pow_succ] at h; exact h)]
      simp only [ofDigits58, List.foldl_cons]
      congr 1; omega

theorem ofDigits58_zeros (n : Nat) (l : List Nat) : ofDigits58 (List.replicate n 0 ++ l) 0 = ofDigits58 l 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, ofDigits58] using ih

theorem digits58_small (steps v : Nat) (tail : List Nat) (h : ∀ d ∈ tail, d < 58) : ∀ d ∈ digits58 steps v tail, d < 58 := by
  induction steps generalizing v tail with
  | zero => exact h
  | succ n ih =>
    unfold digits58
    split
    · exact h
    · refine ih _ _ fun d hd => ?_
      rcases List.mem_cons.1 hd with rfl | hd
      · omega
      · exact h d hd

set_option maxRecDepth 20000 in
theorem alphabet_differs : ∀ d < 58, ∀ e < 58, alphabet.getD d '?' = alphabet.getD e '?' → d = e := by decide

theorem map_alphabet_inj (l l' : List Nat) (h : ∀ d ∈ l, d < 58) (h' : ∀ d ∈ l', d < 58)
    (e : l.map (fun d => alphabet.getD d '?') = l'.map (fun d => alphabet.getD d '?')) : l = l' := by
  induction l generalizing l' with
  | nil => cases l' <;> simp_all
  | cons x xs ih =>
    cases l' with
    | nil => simp at e
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at e
      rw [alphabet_differs x (h x (by simp)) y (h' y (by simp)) e.1,
        ih ys (fun d hd => h d (by simp [hd])) (fun d hd => h' d (by simp [hd])) e.2]

theorem ofBigEndian_snoc (b : Bytes) (x : UInt8) : ofBigEndian (b ++ [x]) = 256 * ofBigEndian b + x.toNat := by
  simp [ofBigEndian]

theorem ofBigEndian_lt (b : Bytes) : ofBigEndian b < 256 ^ b.length := by
  suffices ∀ r : Bytes, ofBigEndian r.reverse < 256 ^ r.length by simpa using this b.reverse
  intro r
  induction r with
  | nil => simp [ofBigEndian]
  | cons x r ih =>
    have := x.toNat_lt
    rw [List.reverse_cons, ofBigEndian_snoc, List.length_cons, Nat.pow_succ]; omega

theorem ofBigEndian_inj (b b' : Bytes) (h : b.length = b'.length) (e : ofBigEndian b = ofBigEndian b') : b = b' := by
  suffices ∀ r r' : Bytes, r.length = r'.length → ofBigEndian r.reverse = ofBigEndian r'.reverse → r = r' by
    simpa using this b.reverse b'.reverse (by simpa using h) (by simpa using e)
  intro r
  induction r with
  | nil => intro r' h _; cases r' <;> simp_all
  | cons x r ih =>
    intro r' h e
    cases r' with
    | nil => simp at h
    | cons y r' =>
      have := x.toNat_lt
      have := y.toNat_lt
      rw [List.reverse_cons, List.reverse_cons, ofBigEndian_snoc, ofBigEndian_snoc] at e
      rw [ih r' (by simpa using h) (by omega), UInt8.toNat_inj.1 (by omega : x.toNat = y.toNat)]

theorem addressesDiffer : AddressesDiffer := by
  intro k k' h h' e
  have value : ∀ k : Bytes, k.length = 32 →
      ofDigits58 (List.replicate (k.takeWhile (· = 0)).length 0 ++ digits58 (2 * k.length) (ofBigEndian k) []) 0 =
        ofBigEndian k := fun k h => by
    have := ofBigEndian_lt k
    rw [h] at this
    rw [ofDigits58_zeros, h, ofDigits58_digits _ _ _ (Nat.lt_trans this (by decide))]
    rfl
  have small : ∀ k : Bytes, ∀ d ∈ List.replicate (k.takeWhile (· = 0)).length 0 ++ digits58 (2 * k.length) (ofBigEndian k) [],
      d < 58 := fun k d hd => by
    rcases List.mem_append.1 hd with hd | hd
    · rw [(List.mem_replicate.1 hd).2]; decide
    · exact digits58_small _ _ _ (by simp) d hd
  have e' := map_alphabet_inj _ _ (small k) (small k') (String.ofList_injective e)
  refine ofBigEndian_inj k k' (h.trans h'.symm) ?_
  rw [← value k h, ← value k' h', e']

end TxReader
