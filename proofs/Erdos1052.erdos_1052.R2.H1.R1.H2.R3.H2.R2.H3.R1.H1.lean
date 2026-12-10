import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R2_H3_R1

/-!
Step `Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R2.H3.R1.H1`: coprimality of `1 + p ^ e` and `p ^ e`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R2_H3_R1.H1 := by
  intro p e
  rw [show 1 + p ^ e = p ^ e + 1 by omega]
  exact (Nat.coprime_self_add_right.mpr (by simp)).symm
