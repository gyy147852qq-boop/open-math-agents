import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1_H1_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R2.H1.R1.H1.R2.H1: the square-root bound, power form
-- Credit: @gyy147852qq-boop

/-!
`p ≤ √x` implies `p ^ 2 ≤ x` (second copy of the step in the Erdős 396 chain)

Target (`reductions/…H1.R1.H1.R2.lean`):

  def H1 : Prop := ∀ p x : ℕ, p ≤ Nat.sqrt x → p ^ 2 ≤ x

Method. Same as its twin: the forward direction `Nat.le_sqrt'.mp` of
`Nat.le_sqrt' : m ≤ Nat.sqrt n ↔ m ^ 2 ≤ n`.
-/

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1_H1_R2.H1 := by
  intro p x h
  exact Nat.le_sqrt'.mp h
