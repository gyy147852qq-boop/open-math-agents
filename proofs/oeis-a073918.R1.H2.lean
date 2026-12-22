import OMAReductions.R_oeis_a073918_R1
import Mathlib

open Nat Finset Real
-- Step oeis-a073918.R1.H2: hypothesis H2 of reduction oeis-a073918.R1

/-!
`p_n / n → ∞`. From Mathlib's `θ(x) ≤ log 4 · x` we get `π(x) log x ≤ (3/2) x`
for large `x` (split the primes at `x^(19/20)`). At `x = p_n` we have `π(p_n) = n + 1`,
so `p_n ≤ C n` would give `(n + 1) log p_n ≤ (3/2) C n`, that is `log p_n < (3/2) C`,
which fails once `n` is large.
-/

namespace O10Cheb
open Real Filter

/-- Primes up to `n`: those at most `y` number at most `y`, the others have `log p ≥ log y`. -/
lemma pi_mul_log_le (n : ℕ) (y : ℝ) (hy : 1 ≤ y) :
    (primeCounting n : ℝ) * Real.log y ≤ y * Real.log y + Chebyshev.theta n := by
  classical
  rw [← primesLE_card_eq_primeCounting, Chebyshev.theta_eq_sum_primesLE_log]
  set S := primesLE n
  have hly : 0 ≤ Real.log y := log_nonneg hy
  have hsplit := card_filter_add_card_filter_not (s := S) (fun p : ℕ => (p : ℝ) ≤ y)
  have hA : ((S.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ) ≤ y := by
    have h1 : (S.filter (fun p : ℕ => (p : ℝ) ≤ y)) ⊆ Icc 1 ⌊y⌋₊ := by
      intro p hp
      rw [mem_filter] at hp
      have hpp : p.Prime := prime_of_mem_primesLE hp.1
      rw [mem_Icc]
      exact ⟨hpp.one_lt.le, le_floor hp.2⟩
    have h2 := card_le_card h1
    rw [card_Icc] at h2
    calc ((S.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
          exact_mod_cast (by omega : (S.filter (fun p : ℕ => (p : ℝ) ≤ y)).card ≤ ⌊y⌋₊)
      _ ≤ y := floor_le (by linarith)
  have hB : ((S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card : ℝ) * Real.log y ≤
      ∑ p ∈ S, Real.log p := by
    calc ((S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card : ℝ) * Real.log y
        = ∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y), Real.log y := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y), Real.log p := by
          apply sum_le_sum
          intro p hp
          rw [mem_filter] at hp
          exact log_le_log (by linarith) (by linarith [not_le.mp hp.2])
      _ ≤ ∑ p ∈ S, Real.log p := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro p _ _
          exact log_natCast_nonneg p
  have hc : (S.card : ℝ) = ((S.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ) +
      ((S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card : ℝ) := by
    exact_mod_cast hsplit.symm
  rw [hc, add_mul]
  nlinarith [mul_le_mul_of_nonneg_right hA hly]

lemma log_four_lt : Real.log 4 < 1.3862943617 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h]; linarith [log_two_lt_d9]

/-- Eventually `π(x) log x ≤ (3/2) x`. -/
lemma pi_log_le : ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    (primeCounting x : ℝ) * Real.log x ≤ 3 / 2 * x := by
  have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).bound
    (show (0 : ℝ) < 1 / 25 by norm_num)
  have hev : ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧ ‖Real.log x‖ ≤ 1 / 25 * ‖x ^ (1 / 20 : ℝ)‖ :=
    (eventually_ge_atTop 2).and hlo
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨X0, fun x hx => ?_⟩
  obtain ⟨hx2, hlog⟩ := hX0 x hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hl0 : 0 ≤ Real.log (x : ℝ) := log_nonneg (by linarith)
  have hr0 : 0 ≤ (x : ℝ) ^ (1 / 20 : ℝ) := rpow_nonneg hxpos.le _
  rw [norm_of_nonneg hl0, norm_of_nonneg hr0] at hlog
  set y : ℝ := (x : ℝ) ^ (19 / 20 : ℝ) with hy
  have hy1 : 1 ≤ y := one_le_rpow (by linarith) (by norm_num)
  have hlogy : Real.log y = 19 / 20 * Real.log x := by
    rw [hy, log_rpow hxpos]
  have hmain := pi_mul_log_le x y hy1
  have htheta := Chebyshev.theta_le_log4_mul_x (x := (x : ℝ)) hxpos.le
  have hyx : y * (x : ℝ) ^ (1 / 20 : ℝ) = x := by
    rw [hy, ← rpow_add hxpos]; norm_num
  have hy0 : 0 ≤ y := by linarith
  have h4 := log_four_lt
  rw [hlogy] at hmain
  -- π log x ≤ y log x + (20/19) θ
  have hA : (primeCounting x : ℝ) * Real.log x ≤ y * Real.log x + 20 / 19 * (Real.log 4 * x) := by
    nlinarith
  have hB : y * Real.log x ≤ x / 25 := by
    calc y * Real.log x ≤ y * (1 / 25 * (x : ℝ) ^ (1 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog hy0
      _ = (y * (x : ℝ) ^ (1 / 20 : ℝ)) / 25 := by ring
      _ = x / 25 := by rw [hyx]
  nlinarith

end O10Cheb

theorem OMA.solution : OMA.R_oeis_a073918_R1.H2 := by
  unfold OMA.R_oeis_a073918_R1.H2
  intro C
  obtain ⟨X, hX⟩ := O10Cheb.pi_log_le
  refine ⟨max X ⌈exp (3 / 2 * C)⌉₊, fun n hn => ?_⟩
  by_contra hle
  push Not at hle
  set p := nth Nat.Prime n with hp
  have hp2 : n + 2 ≤ p := add_two_le_nth_prime n
  have hXp : X ≤ p := by have := le_max_left X ⌈exp (3 / 2 * C)⌉₊; omega
  have hb := hX p hXp
  have hcount : primeCounting p = n + 1 := by
    have h1 : primeCounting' p = n := by rw [hp]; exact primeCounting'_nth_eq n
    have hpp : p.Prime := prime_nth_prime n
    rw [primeCounting_eq_primeCounting'_succ, primeCounting', count_succ,
      ← primeCounting', h1, if_pos hpp]
  rw [hcount] at hb
  have hpR : (p : ℝ) ≤ C * n := by exact_mod_cast hle
  have hppos : (0 : ℝ) < p := by have : 0 < p := by omega
                                 exact_mod_cast this
  have hlogp : Real.log p < 3 / 2 * C := by
    have h1 : ((n : ℝ) + 1) * Real.log p ≤ 3 / 2 * (C * n) := by
      push_cast at hb; nlinarith
    have hl0 : 0 ≤ Real.log (p : ℝ) := log_natCast_nonneg p
    by_contra h2; push Not at h2
    have hlpos : 0 < Real.log (p : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < p))
    have hn0 : (0 : ℝ) ≤ n := cast_nonneg n
    nlinarith [mul_le_mul_of_nonneg_left h2 hn0]
  have hexp : (p : ℝ) < exp (3 / 2 * C) := by
    rw [← exp_log hppos]; exact exp_lt_exp.mpr hlogp
  have hceil : exp (3 / 2 * C) ≤ (⌈exp (3 / 2 * C)⌉₊ : ℝ) := le_ceil _
  have hK : ⌈exp (3 / 2 * C)⌉₊ < n := lt_of_le_of_lt (le_max_right _ _) hn
  have : (p : ℝ) < n := by
    calc (p : ℝ) < _ := hexp
      _ ≤ _ := hceil
      _ < (n : ℝ) := by exact_mod_cast hK
  have : p < n := by exact_mod_cast this
  omega
