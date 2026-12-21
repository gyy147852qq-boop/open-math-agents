import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R1

open Nat Real
open Filter
open scoped Topology Real

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R1.H2 := by
  intro A B hA hB
  have hlim : Tendsto (fun u : ℝ => (log u) ^ (2 : ℝ) / (u / A) ^ (1 / B)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun u : ℝ => log u / u ^ (1 / (2 * B))) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / (2 * B))).tendsto_div_nhds_zero
    have hsq : Tendsto (fun u : ℝ => (log u / u ^ (1 / (2 * B))) ^ (2 : ℕ)) atTop (𝓝 0) := by
      simpa using hlog.pow 2
    have hscaled : Tendsto (fun u : ℝ => A ^ (1 / B) * ((log u / u ^ (1 / (2 * B))) ^ (2 : ℕ))) atTop (𝓝 0) := by
      simpa using hsq.const_mul (A ^ (1 / B))
    refine hscaled.congr' ?_
    refine eventually_atTop.mpr ⟨1, fun u hu => ?_⟩
    dsimp only
    have hu_pos : 0 < u := by linarith
    rw [div_pow, ← rpow_natCast (u ^ (1 / (2 * B))) 2, ← rpow_mul hu_pos.le,
      div_rpow hu_pos.le hA.le]
    have hexp : (1 / (2 * B)) * (2 : ℕ) = 1 / B := by push_cast; field_simp [hB.ne']
    rw [hexp, rpow_two]
    have hA_ne : A ^ (1 / B) ≠ 0 := (rpow_pos_of_pos hA _).ne'
    have hu_ne : u ^ (1 / B) ≠ 0 := (rpow_pos_of_pos hu_pos _).ne'
    field_simp [hA_ne, hu_ne]
  obtain ⟨U, hU⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  set U₀ : ℝ := max (max U 4) (A * (2 : ℝ) ^ B)
  set X₀ : ℝ := exp U₀
  set D : ℝ := exp ((log U₀) ^ (2 : ℝ))
  refine ⟨D, exp_pos _, fun x hx => ?_⟩
  by_cases hxX : x ≤ X₀
  · left
    have hlogx_pos : 0 < log x := log_pos (by linarith)
    have hlogx_le : log x ≤ U₀ := by
      have := log_le_log (by linarith) hxX
      rwa [log_exp] at this
    have hU0_ge4 : 4 ≤ U₀ := le_trans (le_max_right U 4) (le_max_left _ _)
    have hll_le : (log (log x)) ^ (2 : ℝ) ≤ (log U₀) ^ (2 : ℝ) := by
      rw [rpow_two, rpow_two]
      have h1 : log (log x) ≤ log U₀ := log_le_log hlogx_pos hlogx_le
      have hlogx_ge1 : 1 ≤ log x := by
        rw [← log_exp 1]
        exact log_le_log (exp_pos 1) (le_trans exp_one_lt_d9.le (by linarith))
      have hll_nn : 0 ≤ log (log x) := log_nonneg hlogx_ge1
      exact pow_le_pow_left₀ hll_nn h1 2
    dsimp only [D]
    rw [← exp_add]
    exact one_le_exp (by linarith)
  · right
    push Not at hxX
    have hlogx_gt : U₀ < log x := by
      have := log_lt_log (exp_pos U₀) hxX
      rwa [log_exp] at this
    have hlogx_geU : U ≤ log x := le_trans (le_trans (le_max_left U 4) (le_max_left _ _)) hlogx_gt.le
    have hlogx_geA : A * (2 : ℝ) ^ B ≤ log x := le_trans (le_max_right _ _) hlogx_gt.le
    set y : ℝ := (log x / A) ^ (1 / B)
    have hy_ge2 : 2 ≤ y := by
      have h1 : (2 : ℝ) ^ B ≤ log x / A := (le_div_iff₀ hA).mpr (by linarith)
      have h2 := rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / B)
      rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div_cancel hB.ne', rpow_one] at h2
      exact h2
    set m : ℕ := ⌊y⌋₊
    have hm1 : 1 ≤ m := by
      have : 2 ≤ m := le_floor hy_ge2
      omega
    have hm_le_y : (m : ℝ) ≤ y := floor_le (by linarith)
    refine ⟨m, hm1, ?_, ?_⟩
    · have hlogx_pos : 0 < log x := log_pos (by linarith)
      have hpow : (m : ℝ) ^ B ≤ log x / A := by
        have h1 := rpow_le_rpow (cast_nonneg m) hm_le_y hB.le
        dsimp only [y] at h1
        rw [← rpow_mul (div_nonneg hlogx_pos.le hA.le), one_div_mul_cancel hB.ne', rpow_one] at h1
        exact h1
      have hAm : A * (m : ℝ) ^ B ≤ log x := by
        have := (le_div_iff₀ hA).mp hpow
        linarith
      calc exp (A * (m : ℝ) ^ B)
          ≤ exp (log x) := exp_le_exp.mpr hAm
        _ = x := exp_log (by linarith)
    · have hlt := hU (log x) hlogx_geU
      have hlogx_pos : 0 < log x := log_pos (by linarith)
      have hll_lt : (log (log x)) ^ (2 : ℝ) < (1 / 2) * y := by
        dsimp only [y]
        exact (div_lt_iff₀ (rpow_pos_of_pos (div_pos hlogx_pos hA) _)).mp hlt
      have hm_ge : (1 / 2) * y ≤ (m : ℝ) := by
        have := lt_floor_add_one y
        linarith
      have hD_ge1 : 1 ≤ D := by
        dsimp only [D]
        rw [rpow_two]
        exact one_le_exp (sq_nonneg _)
      calc exp (-(m : ℝ))
          ≤ exp (-((log (log x)) ^ (2 : ℝ))) := exp_le_exp.mpr (by linarith)
        _ = 1 * exp (-((log (log x)) ^ (2 : ℝ))) := (one_mul _).symm
        _ ≤ D * exp (-((log (log x)) ^ (2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hD_ge1 (exp_pos _).le
