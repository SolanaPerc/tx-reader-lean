import TxReader.Proofs.Say
import TxReader.Example

/-!
# TxReader.Proofs.Example

Claims about fixed bytes. The kernel computes both sides itself.
-/

set_option autoImplicit false

namespace TxReader

theorem programsNamed : ProgramsNamed := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem whole_text (b : Bytes) (lines : List String)
    (e : (match parseTransaction b with | .ok t => (say t.message).text | .error _ => []) = lines) (hne : lines ≠ []) :
    ∃ t, parseTransaction b = .ok t ∧ WellFormedTransaction t ∧ (say t.message).text = lines := by
  cases ht : parseTransaction b with
  | ok t => rw [ht] at e; exact ⟨t, rfl, (transactionReadsExactly _ _ ht).1, e⟩
  | error p => rw [ht] at e; exact absurd e.symm hne

theorem realTransaction : RealTransaction := whole_text _ _ (by decide +kernel) (by simp)

theorem whole_textV1 (b : Bytes) (lines : List String)
    (v : (match parseTransaction b with | .ok t => t.message.version.maxSize | .error _ => 0) = maxSizeV1)
    (e : (match parseTransaction b with | .ok t => (say t.message).text | .error _ => []) = lines) (hne : lines ≠ []) :
    ∃ t, parseTransaction b = .ok t ∧ WellFormedTransaction t ∧ (∃ c, t.message.version = .v1 c) ∧
      (say t.message).text = lines := by
  obtain ⟨t, h, hw, e⟩ := whole_text b lines e hne
  refine ⟨t, h, hw, ?_, e⟩
  rw [h] at v
  cases hv : t.message.version with
  | v1 c => exact ⟨c, rfl⟩
  | _ => all_goals simp [hv, Version.maxSize, maxSize, maxSizeV1] at v

theorem realTransactionV1 : RealTransactionV1 :=
  whole_textV1 _ _ (by decide +kernel) (by decide +kernel) (by simp)

end TxReader
