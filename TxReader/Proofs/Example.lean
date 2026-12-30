import TxReader.Proofs.Say
import TxReader.Example

/-!
# TxReader.Proofs.Example

Claims about fixed bytes. The kernel computes both sides; no axiom stands for the computation.
-/

set_option autoImplicit false

namespace TxReader

theorem programsNamed : ProgramsNamed := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem realTransaction : RealTransaction := by
  have h : ∀ lines, (match parseTransaction realBytes with | .ok t => (say t.message).text | .error _ => []) = lines →
      lines ≠ [] → ∃ t, parseTransaction realBytes = .ok t ∧ WellFormedTransaction t ∧ (say t.message).text = lines := by
    intro lines e hne
    cases ht : parseTransaction realBytes with
    | ok t => rw [ht] at e; exact ⟨t, rfl, (transactionReadsExactly _ _ ht).1, e⟩
    | error p => rw [ht] at e; exact absurd e.symm hne
  exact h _ (by decide +kernel) (by simp)

end TxReader
