import OMAStatements.S_mo_460923
import Mathlib

open Multiset Real Fin Matrix Polynomial
/-!
The statement is false. Take n = 2, A = !![0, -4; 1/4, 0] (det 1) and M = diag(4, 1/4)
(positive definite, det 1). Then A M Aᵀ = M, so M⁻¹ (A M Aᵀ) = 1 has roots 1, 1 and the
right side is 0, while A Aᵀ = diag(16, 1/16) has roots 16, 1/16 and the left side is
positive since log 16 ≠ 0.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460923.main) := by
  intro h
  have key : ∀ a b : ℝ,
      ((diagonal ![a, b]).charpoly.roots.map (fun t => Real.log t ^ 2)).sum =
        Real.log (![a, b] 0) ^ 2 + Real.log (![a, b] 1) ^ 2 := by
    intro a b
    rw [charpoly_diagonal, prod_univ_two,
      roots_mul (mul_ne_zero (X_sub_C_ne_zero _)
        (X_sub_C_ne_zero _)),
      roots_X_sub_C, roots_X_sub_C, map_add,
      map_singleton, map_singleton, Multiset.sum_add,
      sum_singleton, sum_singleton]
  have hAt : (!![(0 : ℝ), -4; 1 / 4, 0]).transpose = !![0, 1 / 4; -4, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdetA : Matrix.det !![(0 : ℝ), -4; 1 / 4, 0] = 1 := by
    rw [det_fin_two_of]
    norm_num
  have hMpd : (diagonal ![(4 : ℝ), 1 / 4]).PosDef :=
    PosDef.diagonal (forall_fin_two.2 ⟨by norm_num, by norm_num⟩)
  have hdetM : (diagonal ![(4 : ℝ), 1 / 4]).det = 1 := by
    rw [det_diagonal, prod_univ_two]
    norm_num
  have hu : IsUnit (diagonal ![(4 : ℝ), 1 / 4]).det := by
    rw [hdetM]
    exact isUnit_one
  have hN : !![(0 : ℝ), -4; 1 / 4, 0] * diagonal ![4, 1 / 4] *
      (!![(0 : ℝ), -4; 1 / 4, 0]).transpose = diagonal ![4, 1 / 4] := by
    rw [hAt, diagonal_fin_two, mul_fin_two, mul_fin_two]
    norm_num
  have hD : !![(0 : ℝ), -4; 1 / 4, 0] * !![(0 : ℝ), 1 / 4; -4, 0] =
      diagonal ![16, 1 / 16] := by
    rw [mul_fin_two, diagonal_fin_two]
    norm_num
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hR : OMA.S_mo_460923.distance (diagonal ![(4 : ℝ), 1 / 4])
      (!![(0 : ℝ), -4; 1 / 4, 0] * diagonal ![4, 1 / 4] *
        (!![(0 : ℝ), -4; 1 / 4, 0]).transpose) = 0 := by
    rw [OMA.S_mo_460923.distance, hN, nonsing_inv_mul _ hu, h1, key]
    simp
  have hL : 0 < OMA.S_mo_460923.distance 1
      (!![(0 : ℝ), -4; 1 / 4, 0] * 1 * (!![(0 : ℝ), -4; 1 / 4, 0]).transpose) := by
    rw [OMA.S_mo_460923.distance, inv_one, one_mul, mul_one, hAt, hD, key]
    apply div_pos (sqrt_pos.2 ?_) two_pos
    exact add_pos_of_pos_of_nonneg
      (pow_pos (log_pos (by norm_num : (1 : ℝ) < 16)) 2) (sq_nonneg _)
  have hspec := h 2 !![(0 : ℝ), -4; 1 / 4, 0] (diagonal ![4, 1 / 4]) hdetA ⟨hMpd, hdetM⟩
  exact absurd (hspec.trans_eq hR) (not_le.2 hL)
