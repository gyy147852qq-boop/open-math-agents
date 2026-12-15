import OMAStatements.S_mo_405692
import Mathlib

open Nat Polynomial
namespace OMA.MO405692

open OMA.S_mo_405692

open OMA.S_mo_405692

theorem part1 : ∀ x : ℕ, ∃ y z : ℕ, x < y ∧ y ^ 2 = 2 * z ^ 2 + 1 := by
  intro x
  induction x with
  | zero => exact ⟨3, 2, by norm_num, by norm_num⟩
  | succ n ih =>
    obtain ⟨y, z, hy, h⟩ := ih
    refine ⟨3 * y + 4 * z, 2 * y + 3 * z, by omega, ?_⟩
    zify at h ⊢
    linear_combination h

/-- Polynomial solutions of the Pell equation over a domain of characteristic zero are constant. -/
theorem pell_const {D : Type*} [CommRing D] [IsDomain D] [CharZero D]
    (y z : Polynomial D) (h : y ^ 2 = 2 * z ^ 2 + 1) : y.natDegree = 0 := by
  by_contra hn
  have h2 : (2 : Polynomial D) = C 2 := (map_ofNat C 2).symm
  have h2ne : (2 : D) ≠ 0 := two_ne_zero
  have hdy : (y ^ 2).natDegree = 2 * y.natDegree := natDegree_pow y 2
  have hdz : (C 2 * z ^ 2).natDegree = 2 * z.natDegree := by
    rw [natDegree_C_mul h2ne, natDegree_pow]
  have hle : (2 * z ^ 2 + 1 : Polynomial D).natDegree ≤ 2 * z.natDegree := by
    rw [h2]
    refine (natDegree_add_le _ _).trans ?_
    rw [natDegree_one, hdz]
    exact (max_eq_left (zero_le _)).le
  have hzpos : 0 < z.natDegree := by
    rw [← h, hdy] at hle
    omega
  have hlt : (1 : Polynomial D).degree < (C 2 * z ^ 2).degree :=
    degree_lt_degree (by rw [natDegree_one, hdz]; omega)
  have hlc : y.leadingCoeff ^ 2 = 2 * z.leadingCoeff ^ 2 := by
    have := congrArg leadingCoeff h
    rw [h2, leadingCoeff_add_of_degree_lt' hlt, leadingCoeff_pow,
      leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow] at this
    exact this
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hzpos
  obtain ⟨a, ha⟩ : ∃ a, a = y.leadingCoeff := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = z.leadingCoeff := ⟨_, rfl⟩
  rw [← ha, ← hb] at hlc
  have hb0 : b ≠ 0 := by rw [hb]; exact leadingCoeff_ne_zero.mpr hz0
  have hab' : (C a : Polynomial D) ^ 2 = 2 * (C b) ^ 2 := by
    rw [← map_pow, hlc, map_mul, map_pow, map_ofNat]
  have hPQ : (C b * y - C a * z) * (C b * y + C a * z)
      = C (b ^ 2) := by
    rw [map_pow]
    linear_combination (C b) ^ 2 * h - z ^ 2 * hab'
  have hb2 : (C (b ^ 2) : Polynomial D) ≠ 0 :=
    C_ne_zero.mpr (pow_ne_zero 2 hb0)
  have hP0 : (C b * y - C a * z) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hPQ; exact hb2 hPQ.symm
  have hQ0 : (C b * y + C a * z) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hPQ; exact hb2 hPQ.symm
  have hdeg := congrArg natDegree hPQ
  rw [natDegree_mul hP0 hQ0, natDegree_C] at hdeg
  have hsum : C (2 * b) * y
      = (C b * y - C a * z) + (C b * y + C a * z) := by
    rw [map_mul, map_ofNat]; ring
  have hy : (C (2 * b) * y).natDegree = y.natDegree :=
    natDegree_C_mul (mul_ne_zero h2ne hb0)
  have hle2 := natDegree_add_le (C b * y - C a * z)
    (C b * y + C a * z)
  rw [← hsum, hy] at hle2
  omega

theorem part2 (D : Type*) [CommRing D] [LinearOrder D] [IsStrictOrderedRing D]
    (R : ℕ → Subring D) :
    ¬ ∃ u : Polynomial D, Admissible R u ∧ Below 0 u ∧
        ∀ x : Polynomial D, Admissible R x →
          ∃ w y z : Polynomial D,
            Admissible R w ∧ Admissible R y ∧ Admissible R z ∧
            Below x (u * (w + 1)) ∧ ¬ Below (x * u) w ∧
            Below w y ∧ y ^ 2 = 2 * z ^ 2 + 1 := by
  rintro ⟨u, -, -, hx⟩
  have hadm : Admissible R (X ^ (u.natDegree + 1)) := by
    unfold Admissible
    refine ⟨fun i => ?_, ?_⟩
    · rw [coeff_X_pow]
      split_ifs
      · exact (R i).one_mem
      · exact (R i).zero_mem
    · rw [leadingCoeff_X_pow]; exact zero_le_one
  obtain ⟨w, y, z, hw, -, -, hbx, -, hwy, hpell⟩ := hx _ hadm
  have hy0 : y.natDegree = 0 := pell_const y z hpell
  have hw0 : w.natDegree = 0 := by
    by_contra hne
    have hlt : y.degree < w.degree := degree_lt_degree (by omega)
    have hlc : (y - w).leadingCoeff = - w.leadingCoeff := by
      rw [sub_eq_add_neg,
        leadingCoeff_add_of_degree_lt (by rwa [degree_neg]),
        leadingCoeff_neg]
    unfold Below at hwy
    rw [hlc] at hwy
    have hw2 : 0 ≤ w.leadingCoeff := hw.2
    linarith
  have hdeg : (u * (w + 1)).natDegree
      < (X ^ (u.natDegree + 1) : Polynomial D).natDegree := by
    rw [natDegree_X_pow]
    have h1 : (w + 1).natDegree ≤ 0 := by
      refine (natDegree_add_le _ _).trans ?_
      simp [hw0]
    have h3 := natDegree_mul_le (p := u) (q := w + 1)
    omega
  have hlc : (u * (w + 1) - X ^ (u.natDegree + 1)).leadingCoeff = -1 := by
    rw [sub_eq_add_neg, leadingCoeff_add_of_degree_lt
      (by rw [degree_neg]; exact degree_lt_degree hdeg),
      leadingCoeff_neg, leadingCoeff_X_pow]
  unfold Below at hbx
  rw [hlc] at hbx
  linarith

theorem main' :
    (∀ x : ℕ, ∃ y z : ℕ, x < y ∧ y ^ 2 = 2 * z ^ 2 + 1) ∧
    (∀ (D : Type*) [CommRing D] [LinearOrder D] [IsStrictOrderedRing D]
      (R : ℕ → Subring D), Monotone R → R 0 = ⊥ →
      ¬ ∃ u : Polynomial D, Admissible R u ∧ Below 0 u ∧
        ∀ x : Polynomial D, Admissible R x →
          ∃ w y z : Polynomial D,
            Admissible R w ∧ Admissible R y ∧ Admissible R z ∧
            Below x (u * (w + 1)) ∧ ¬ Below (x * u) w ∧
            Below w y ∧ y ^ 2 = 2 * z ^ 2 + 1) :=
  ⟨part1, fun D _ _ _ R _ _ => part2 D R⟩

end OMA.MO405692

theorem OMA.solution : type_of% @OMA.S_mo_405692.main := by
  exact OMA.MO405692.main'
