import OMAStatements.S_mo_369853
import Mathlib

open Nat Finset Real
namespace OMA.P_mo_369853

theorem term_le (a : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M) (ha : ∀ n, ‖a n‖ ≤ M) (x p : ℕ) (hx : 0 < x)
    (hp : 0 < p) :
    ‖(p : ℂ) / (x : ℂ) * ∑ k ∈ Icc 1 (x / p), a (p * k) -
      (1 / (x : ℂ)) * ∑ k ∈ Icc 1 x, a k‖ ≤ 2 * M := by
  have h1 : ‖∑ k ∈ Icc 1 (x / p), a (p * k)‖ ≤ ((x / p : ℕ) : ℝ) * M := by
    calc _ ≤ ∑ k ∈ Icc 1 (x / p), ‖a (p * k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Icc 1 (x / p), M := sum_le_sum fun k _ => ha _
      _ = _ := by simp
  have h2 : ‖∑ k ∈ Icc 1 x, a k‖ ≤ (x : ℝ) * M := by
    calc _ ≤ ∑ k ∈ Icc 1 x, ‖a k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Icc 1 x, M := sum_le_sum fun k _ => ha _
      _ = _ := by simp
  have hxp : (p : ℝ) * ((x / p : ℕ) : ℝ) ≤ x := by exact_mod_cast mul_div_le x p
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have hpr : (0 : ℝ) ≤ p := cast_nonneg p
  have e1 : ‖(p : ℂ) / (x : ℂ)‖ = (p : ℝ) / x := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have e2 : ‖1 / (x : ℂ)‖ = 1 / (x : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  calc _ ≤ ‖(p : ℂ) / (x : ℂ) * ∑ k ∈ Icc 1 (x / p), a (p * k)‖ +
        ‖(1 / (x : ℂ)) * ∑ k ∈ Icc 1 x, a k‖ := norm_sub_le _ _
    _ = (p : ℝ) / x * ‖∑ k ∈ Icc 1 (x / p), a (p * k)‖ +
        1 / (x : ℝ) * ‖∑ k ∈ Icc 1 x, a k‖ := by rw [norm_mul, norm_mul, e1, e2]
    _ ≤ (p : ℝ) / x * (((x / p : ℕ) : ℝ) * M) + 1 / (x : ℝ) * ((x : ℝ) * M) := by
        gcongr
    _ ≤ M + M := by
        gcongr
        · rw [div_mul_eq_mul_div, div_le_iff₀ hxr]
          nlinarith [mul_le_mul_of_nonneg_right hxp hM]
        · rw [← mul_assoc, one_div, inv_mul_cancel₀ hxr.ne', one_mul]
    _ = 2 * M := by ring

theorem pi_le (Q : ℕ) (hQ : 1 < Q) :
    (primeCounting Q : ℝ) ≤ Real.sqrt Q + Real.log 4 * Q / Real.log (Real.sqrt Q) := by
  set s := Real.sqrt Q with hs
  have hs1 : 1 < s := by
    rw [hs, lt_sqrt (by norm_num)]
    have : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
    linarith
  have hL : 0 < Real.log s := log_pos hs1
  rw [← primesLE_card_eq_primeCounting,
    ← card_filter_add_card_filter_not (s := primesLE Q) (fun p : ℕ => (p : ℝ) ≤ s)]
  push_cast
  have hA : (((primesLE Q).filter (fun p : ℕ => (p : ℝ) ≤ s)).card : ℝ) ≤ s := by
    have hsub : (primesLE Q).filter (fun p : ℕ => (p : ℝ) ≤ s) ⊆ Icc 1 ⌊s⌋₊ := by
      intro p hp
      rw [mem_filter] at hp
      have hpp : p.Prime := by
        have := hp.1
        unfold primesLE at this
        exact prime_of_mem_primesBelow this
      rw [mem_Icc]
      exact ⟨hpp.one_lt.le, le_floor hp.2⟩
    have := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    calc (((primesLE Q).filter (fun p : ℕ => (p : ℝ) ≤ s)).card : ℝ) ≤ (⌊s⌋₊ : ℝ) := by
          exact_mod_cast this
      _ ≤ s := floor_le (by linarith)
  have hB : (((primesLE Q).filter (fun p : ℕ => ¬ (p : ℝ) ≤ s)).card : ℝ) * Real.log s ≤
      Real.log 4 * Q := by
    calc (((primesLE Q).filter (fun p : ℕ => ¬ (p : ℝ) ≤ s)).card : ℝ) * Real.log s
        = ∑ p ∈ (primesLE Q).filter (fun p : ℕ => ¬ (p : ℝ) ≤ s), Real.log s := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ (primesLE Q).filter (fun p : ℕ => ¬ (p : ℝ) ≤ s), Real.log p := by
          apply sum_le_sum
          intro p hp
          rw [mem_filter] at hp
          exact log_le_log (by linarith) (not_le.mp hp.2).le
      _ ≤ ∑ p ∈ primesLE Q, Real.log p :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun p _ _ => log_natCast_nonneg p)
      _ = Chebyshev.theta Q := (Chebyshev.theta_eq_sum_primesLE_log Q).symm
      _ ≤ Real.log 4 * Q := Chebyshev.theta_le_log4_mul_x (cast_nonneg _)
  have hB' : (((primesLE Q).filter (fun p : ℕ => ¬ (p : ℝ) ≤ s)).card : ℝ) ≤
      Real.log 4 * Q / Real.log s := by
    rw [le_div_iff₀ hL]; exact hB
  linarith

end OMA.P_mo_369853

open OMA.P_mo_369853 in
theorem OMA.solution : type_of% @OMA.S_mo_369853.main := by
  intro a M hM ha x Q hx hQ
  dsimp only
  have hQr : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hsum : ∑ p ∈ Q.primesLE, ‖(p : ℂ) / (x : ℂ) * ∑ k ∈ Icc 1 (x / p), a (p * k) -
      (1 / (x : ℂ)) * ∑ k ∈ Icc 1 x, a k‖ ≤ (primeCounting Q : ℝ) * (2 * M) := by
    calc _ ≤ ∑ p ∈ Q.primesLE, 2 * M := by
          apply sum_le_sum
          intro p hp
          have hpp : p.Prime := by
            unfold primesLE at hp
            exact prime_of_mem_primesBelow hp
          exact term_le a M hM ha x p hx hpp.pos
      _ = _ := by rw [sum_const, primesLE_card_eq_primeCounting, nsmul_eq_mul]
  have part1 : (∑ p ∈ Q.primesLE, ‖(p : ℂ) / (x : ℂ) * ∑ k ∈ Icc 1 (x / p), a (p * k) -
      (1 / (x : ℂ)) * ∑ k ∈ Icc 1 x, a k‖) / (Q : ℝ) ≤
      2 * M * ((primeCounting Q : ℝ) / Q) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hQr]
    linarith
  refine ⟨part1, part1.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  rw [div_le_iff₀ hQr, add_mul, div_mul_cancel₀ _ hQr.ne']
  have := pi_le Q hQ
  have e : Real.log 4 / Real.log (Real.sqrt Q) * Q = Real.log 4 * Q / Real.log (Real.sqrt Q) := by
    ring
  linarith
