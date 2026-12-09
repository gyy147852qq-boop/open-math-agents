import OMAReductions.R_oeis_a273003_R1
import Mathlib

-- Step oeis-a273003.R1.H1: F(16) = 987 has descending decimal digits
-- Credit: @gyy147852qq-boop

/-!
`987` is the sixteenth Fibonacci number, and its digits are in descending order
(step `oeis-a273003.R1.H1`)

Target (`reductions/oeis-a273003.R1.lean`):

  def H1 : Prop := 987 ∈ {x : ℕ | ∃ n : ℕ, Nat.fib n = x ∧ IsDescendingDigits x}

where `IsDescendingDigits x` says that `(Nat.digits 10 x).reverse`, the decimal digits read from
the most significant one, is non-increasing.

Method. The witness is `n = 16`: kernel evaluation gives `Nat.fib 16 = 987`, and
`Nat.digits 10 987 = [7, 8, 9]`, whose reverse `[9, 8, 7]` is non-increasing. Both facts are
closed by `decide`. This is the "987 itself is a term" half of the A273003 conjecture; the other
half (that no larger Fibonacci number has this property) is the open part.
-/

theorem OMA.solution : OMA.R_oeis_a273003_R1.H1 := by
  unfold OMA.R_oeis_a273003_R1.H1
  rw [Set.mem_ofPred_eq]
  refine ⟨16, by decide, ?_⟩
  unfold OMA.S_oeis_a273003.IsDescendingDigits
  decide
