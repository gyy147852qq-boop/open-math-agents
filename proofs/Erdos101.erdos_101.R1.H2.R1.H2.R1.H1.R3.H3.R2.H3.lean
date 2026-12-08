import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2
import Mathlib

/-!
Step `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3.R2.H3` of the merged reduction
`reductions/Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3.R2.lean`:
`∀ a : ℕ, 0 ≤ a` (nonnegativity on `ℕ`).
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2.H3 :=
  fun a => Nat.zero_le a
