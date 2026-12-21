import OMAStatements.S_mo_490734

open Real Fin
open OMA.S_mo_490734

namespace OMA.P_mo_490734

lemma dt (t x : ℝ) : deriv (fun s => sin s * sin x) t = cos t * sin x :=
  ((hasDerivAt_sin t).mul_const (sin x)).deriv

lemma dx (t : ℝ) : deriv (fun y => sin t * sin y) = fun x => sin t * cos x := by
  funext x
  exact ((hasDerivAt_sin x).const_mul (sin t)).deriv

lemma dxx (t x : ℝ) : deriv (fun y => sin t * cos y) x = sin t * (-sin x) :=
  ((hasDerivAt_cos x).const_mul (sin t)).deriv

end OMA.P_mo_490734

open OMA.P_mo_490734 in
theorem OMA.solution : type_of% @OMA.S_mo_490734.main := by
  refine ⟨?_, ?_⟩
  · refine ⟨1, fun t x => sin t * sin x, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
      fun t x => cos t * sin x + 1 / 2 * (sin t * sin x),
      one_pos, ?_, ⟨0, fun _ _ => by simp⟩, ⟨0, fun _ _ => by simp⟩, ⟨0, fun _ _ => by simp⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨1, fun t x => ?_⟩
      rw [abs_mul]
      exact mul_le_one₀ (abs_sin_le_one t) (abs_nonneg _) (abs_sin_le_one x)
    · refine ⟨2, fun t x => ?_⟩
      have h1 : |cos t * sin x| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one₀ (abs_cos_le_one t) (abs_nonneg _) (abs_sin_le_one x)
      have h2 : |sin t * sin x| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one₀ (abs_sin_le_one t) (abs_nonneg _) (abs_sin_le_one x)
      calc _ ≤ |cos t * sin x| + |1 / 2 * (sin t * sin x)| := abs_add_le _ _
        _ ≤ 2 := by
          have h3 : |1 / 2 * (sin t * sin x)| = 1 / 2 * |sin t * sin x| := by
            rw [abs_mul]
            norm_num
          rw [h3]
          linarith
    · intro t x
      refine ⟨?_, ?_, ?_⟩
      · fun_prop
      · fun_prop
      · show DifferentiableAt ℝ (deriv (fun y => sin t * sin y)) x
        rw [dx]
        fun_prop
    · intro t x
      show deriv (fun s => sin s * sin x) t =
        1 ^ 2 / 2 * deriv (deriv (fun y => sin t * sin y)) x +
        0 * deriv (fun y => sin t * sin y) x + 0 * (sin t * sin x) +
        (cos t * sin x + 1 / 2 * (sin t * sin x))
      rw [dt, dx, dxx]
      ring
    · intro t x
      simp only [sin_neg]
      refine ⟨by ring, by ring, by ring⟩
    · intro t x
      refine ⟨by fun_prop, ?_⟩
      show deriv (fun s => sin s * sin x) t =
        1 ^ 2 / 2 * deriv (deriv (fun y => sin t * sin y)) x +
        deriv (fun y => (0:ℝ) * (sin t * sin y)) x +
        (cos t * sin x + 1 / 2 * (sin t * sin x))
      rw [dt, dx, dxx]
      simp only [zero_mul, deriv_const]
      ring
    · intro h
      have hs : 0 < sin 1 := sin_pos_of_pos_of_lt_pi one_pos (by linarith [pi_gt_three])
      have hc : Crossings (fun x => sin 1 * sin x) 1 := by
        refine ⟨fun i => 2 * (i : ℝ) - 1, ?_, ?_⟩
        · rw [strictMono_iff_lt_succ]
          intro i
          fin_cases i
          norm_num
        · intro i
          fin_cases i
          norm_num
          nlinarith [mul_pos (mul_pos hs hs) (mul_pos hs hs)]
      obtain ⟨y, _, hy⟩ := h 0 1 le_rfl zero_le_one 1 hc
      have := hy 0
      simp at this
  · intro σ u a b c _ _ hb _ heq hK hprem
    obtain ⟨K, hK⟩ := hK
    apply hprem (fun t x => b t x + c t x / u t x)
    · obtain ⟨M, hM⟩ := hb
      refine ⟨M + |K|, fun t x => ?_⟩
      have hd : |c t x / u t x| ≤ |K| := by
        rcases eq_or_ne (u t x) 0 with h | h
        · simp [h]
        · rw [abs_div, div_le_iff₀ (abs_pos.mpr h)]
          exact (hK t x).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _))
      exact (abs_add_le _ _).trans (add_le_add (hM t x) hd)
    · intro t x
      rw [heq t x]
      rcases eq_or_ne (u t x) 0 with h | h
      · have hc : c t x = 0 := by
          have := hK t x
          rw [h, abs_zero, mul_zero] at this
          exact abs_nonpos_iff.mp this
        simp [h, hc]
      · simp only
        rw [add_mul, div_mul_cancel₀ _ h]
        ring
