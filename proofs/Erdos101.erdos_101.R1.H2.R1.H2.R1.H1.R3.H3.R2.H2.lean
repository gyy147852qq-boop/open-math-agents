import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2
import Mathlib

/-!
Step `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3.R2.H2` of the merged reduction
`reductions/Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3.R2.lean`:
`∀ a b : ℕ, a * b = b * a` (commutativity of multiplication on `ℕ`).
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2.H2 :=
  fun a b => Nat.mul_comm a b
