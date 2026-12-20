import OMAStatements.S_mo_48705
import Mathlib

open Nat Polynomial
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48705.main) := by
  intro hmain
  apply hmain 0 2
  have hsq : ∀ b : ZMod 7, b ^ 2 ≠ 5 := by decide
  have hcube : ∀ b : ZMod 7, b ^ 3 ≠ 5 := by decide
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hf_eq : (X ^ 6 + C (0 : ZMod 7) * X + C 2 :
      Polynomial (ZMod 7)) = X ^ 6 - C 5 := by
    rw [map_zero, zero_mul, add_zero, sub_eq_add_neg, ← map_neg]
    congr 2
  rw [hf_eq]
  have hmon : (X ^ 6 - C 5 : Polynomial (ZMod 7)).Monic :=
    monic_X_pow_sub_C 5 (by norm_num)
  have hdeg : (X ^ 6 - C 5 : Polynomial (ZMod 7)).natDegree = 6 :=
    natDegree_X_pow_sub_C
  have key : ∀ h : Polynomial (ZMod 7), Irreducible h →
      h ∣ X ^ 6 - C 5 → 6 ∣ h.natDegree := by
    intro h hh hdvd
    have : Fact (Irreducible h) := ⟨hh⟩
    have : Module.Finite (ZMod 7) (AdjoinRoot h) := (AdjoinRoot.powerBasis hh.ne_zero).finite
    have hα : (AdjoinRoot.root h) ^ 6 = 5 := by
      have h0 : aeval (AdjoinRoot.root h)
          (X ^ 6 - C 5 : Polynomial (ZMod 7)) = 0 := by
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
        exact hdvd
      simp only [map_sub, map_pow, aeval_X, aeval_C] at h0
      rw [sub_eq_zero] at h0
      rw [h0]
      rfl
    have hfin : Module.finrank (ZMod 7) (AdjoinRoot h) = h.natDegree := by
      rw [(AdjoinRoot.powerBasis hh.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    have h2 : 2 ∣ h.natDegree := by
      have hβ : minpoly (ZMod 7) ((AdjoinRoot.root h) ^ 3) = X ^ 2 - C 5 := by
        refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ ?_).symm
        · exact X_pow_sub_C_irreducible_of_prime prime_two hsq
        · simp only [map_sub, map_pow, aeval_X, aeval_C]
          rw [← pow_mul, hα, sub_eq_zero]
          rfl
        · exact monic_X_pow_sub_C _ (by norm_num)
      have hd := minpoly.degree_dvd (IsIntegral.of_finite (ZMod 7) ((AdjoinRoot.root h) ^ 3))
      rwa [hβ, natDegree_X_pow_sub_C, hfin] at hd
    have h3 : 3 ∣ h.natDegree := by
      have hγ : minpoly (ZMod 7) ((AdjoinRoot.root h) ^ 2) = X ^ 3 - C 5 := by
        refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ ?_).symm
        · exact X_pow_sub_C_irreducible_of_prime prime_three hcube
        · simp only [map_sub, map_pow, aeval_X, aeval_C]
          rw [← pow_mul, hα, sub_eq_zero]
          rfl
        · exact monic_X_pow_sub_C _ (by norm_num)
      have hd := minpoly.degree_dvd (IsIntegral.of_finite (ZMod 7) ((AdjoinRoot.root h) ^ 2))
      rwa [hγ, natDegree_X_pow_sub_C, hfin] at hd
    omega
  have hf0 := hmon.ne_zero
  have hfu : ¬ IsUnit (X ^ 6 - C 5 : Polynomial (ZMod 7)) := by
    intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨h, hh, g, hg⟩ := WfDvdMonoid.exists_irreducible_factor hfu hf0
  have h6 := key h hh ⟨g, hg⟩
  have hpos : 0 < h.natDegree := Irreducible.natDegree_pos hh
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hf0 hg
  have hdegs := natDegree_mul hh.ne_zero hg0
  rw [← hg, hdeg] at hdegs
  have hg_deg : g.natDegree = 0 := by omega
  have hgu : IsUnit g := by
    rw [natDegree_eq_zero] at hg_deg
    obtain ⟨c, rfl⟩ := hg_deg
    refine isUnit_C.mpr (IsUnit.mk0 c ?_)
    rintro rfl
    exact hg0 (by simp)
  rw [hg]
  exact (irreducible_mul_isUnit hgu).mpr hh
