import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H3.R1.H1.R1.H1.R1.H1: sqrt comparison, reversed form
-- Credit: @gyy147852qq-boop

/-!
`N < p ^ 2 ↔ √N < p` (step `…H1.R1.H1.R1.H1` of the Erdős 396 chain)

Target (`reductions/…H1.R1.H1.R1.lean`):

  def H1 : Prop := ∀ N p : ℕ, N < p ^ 2 ↔ Nat.sqrt N < p

Method. This is `Nat.sqrt_lt' : Nat.sqrt m < n ↔ m < n ^ 2` with the two sides swapped, i.e. the
`Iff.symm` of it, for `m := N` and `n := p`.
-/

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1_H1_R1.H1 := by
  intro N p
  exact Nat.sqrt_lt'.symm
