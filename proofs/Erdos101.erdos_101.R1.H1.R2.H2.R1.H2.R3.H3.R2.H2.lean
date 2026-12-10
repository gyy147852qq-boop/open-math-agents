import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R3_H3_R2

/-!
Step `Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R3.H3.R2.H2`: cardinality of a subset of a finite planar point set.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R3_H3_R2.H2 := by
  intro S X Y Z hX hY hZ
  exact ⟨Finset.card_le_card hX, Finset.card_le_card hY, Finset.card_le_card hZ⟩
