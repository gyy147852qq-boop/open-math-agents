import OMAStatements.S_mo_500323
import Mathlib

open Real Fin
namespace P500323
open OMA.S_mo_500323 Real

theorem sinp {θ : ℝ} (h : 0 < θ ∧ θ < Real.pi) : 0 < sin θ :=
  sin_pos_of_pos_of_lt_pi h.1 h.2

noncomputable def polar (Y : Type) : ConePt (SuspPt Y) → ℝ × ConePt Y
  | .apex => (0, .apex)
  | .pt .north r _ => (r, .apex)
  | .pt .south r _ => (-r, .apex)
  | .pt (.mid y θ hθ) r hr => (r * cos θ, .pt y (r * sin θ) (mul_pos hr (sinp hθ)))

theorem rad_pos {t ρ : ℝ} (hρ : 0 < ρ) : 0 < sqrt (t ^ 2 + ρ ^ 2) :=
  sqrt_pos.mpr (by positivity)

theorem ratio_bounds {t ρ : ℝ} (hρ : 0 < ρ) :
    -1 < t / sqrt (t ^ 2 + ρ ^ 2) ∧ t / sqrt (t ^ 2 + ρ ^ 2) < 1 := by
  have hR := rad_pos (t := t) hρ
  have habs : |t| < sqrt (t ^ 2 + ρ ^ 2) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  constructor
  · rw [lt_div_iff₀ hR]; linarith [neg_abs_le t]
  · rw [div_lt_one hR]; linarith [le_abs_self t]

noncomputable def unpolar (Y : Type) : ℝ × ConePt Y → ConePt (SuspPt Y)
  | (t, .apex) => if h : 0 < t then .pt .north t h else
      if h' : t < 0 then .pt .south (-t) (neg_pos.mpr h') else .apex
  | (t, .pt y ρ hρ) => .pt (.mid y (arccos (t / sqrt (t ^ 2 + ρ ^ 2)))
      ⟨arccos_pos.mpr (ratio_bounds hρ).2, arccos_lt_pi.mpr (ratio_bounds hρ).1⟩)
      (sqrt (t ^ 2 + ρ ^ 2)) (rad_pos hρ)

theorem pt_eq {Z : Type} {y : Z} {r r' : ℝ} {h : 0 < r} {h' : 0 < r'} (e : r = r') :
    ConePt.pt y r h = ConePt.pt y r' h' := by
  subst e; rfl

theorem mid_eq {Y : Type} {y : Y} {θ θ' : ℝ} {h : 0 < θ ∧ θ < Real.pi}
    {h' : 0 < θ' ∧ θ' < Real.pi} {r r' : ℝ} {hr : 0 < r} {hr' : 0 < r'}
    (e1 : θ = θ') (e2 : r = r') :
    ConePt.pt (SuspPt.mid y θ h) r hr = ConePt.pt (SuspPt.mid y θ' h') r' hr' := by
  subst e1; subst e2; rfl

theorem polar_left (Y : Type) (P : ConePt (SuspPt Y)) : unpolar Y (polar Y P) = P := by
  rcases P with _ | ⟨σ, r, hr⟩
  · simp only [polar, unpolar]
    rw [dif_neg (lt_irrefl 0), dif_neg (lt_irrefl 0)]
  · rcases σ with _ | _ | ⟨y, θ, hθ⟩
    · simp only [polar, unpolar]
      rw [dif_pos hr]
    · simp only [polar, unpolar]
      rw [dif_neg (by linarith : ¬ (0 < -r)), dif_pos (by linarith : -r < 0)]
      exact pt_eq (neg_neg r)
    · simp only [polar, unpolar]
      have hR : sqrt ((r * cos θ) ^ 2 + (r * sin θ) ^ 2) = r := by
        rw [show (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 by
          linear_combination r ^ 2 * sin_sq_add_cos_sq θ]
        exact sqrt_sq hr.le
      apply mid_eq
      · rw [hR, mul_div_cancel_left₀ _ hr.ne', arccos_cos hθ.1.le hθ.2.le]
      · exact hR

theorem polar_right (Y : Type) (Z : ℝ × ConePt Y) : polar Y (unpolar Y Z) = Z := by
  rcases Z with ⟨t, _ | ⟨y, ρ, hρ⟩⟩
  · simp only [unpolar]
    by_cases h : 0 < t
    · rw [dif_pos h]; simp only [polar]
    · rw [dif_neg h]
      by_cases h' : t < 0
      · rw [dif_pos h']; simp only [polar, neg_neg]
      · rw [dif_neg h']
        have : t = 0 := by linarith [not_lt.mp h, not_lt.mp h']
        subst this
        simp only [polar]
  · simp only [unpolar, polar]
    have hR := rad_pos (t := t) hρ
    have hb := ratio_bounds (t := t) hρ
    have hsq : sqrt (t ^ 2 + ρ ^ 2) ^ 2 = t ^ 2 + ρ ^ 2 := sq_sqrt (by positivity)
    have hne : sqrt (t ^ 2 + ρ ^ 2) ≠ 0 := hR.ne'
    refine Prod.ext ?_ ?_
    · show sqrt (t ^ 2 + ρ ^ 2) * cos (arccos (t / sqrt (t ^ 2 + ρ ^ 2))) = t
      rw [cos_arccos hb.1.le hb.2.le]
      field_simp
    · apply pt_eq
      rw [sin_arccos]
      have hne2 : t ^ 2 + ρ ^ 2 ≠ 0 := by positivity
      have e : 1 - (t / sqrt (t ^ 2 + ρ ^ 2)) ^ 2 = (ρ / sqrt (t ^ 2 + ρ ^ 2)) ^ 2 := by
        rw [div_pow, div_pow, hsq]
        field_simp
        ring
      rw [e, sqrt_sq (div_pos hρ hR).le]
      field_simp

noncomputable def polarEquiv (Y : Type) : ConePt (SuspPt Y) ≃ ℝ × ConePt Y :=
  ⟨polar Y, unpolar Y, polar_left Y, polar_right Y⟩

theorem cd_pt {Z : Type} (d : Z → Z → ℝ) (x y : Z) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    coneDist d (.pt x r hr) (.pt y s hs) =
      sqrt (r ^ 2 + s ^ 2 - 2 * r * s * cos (min (d x y) Real.pi)) := rfl

theorem cd_sq {Z : Type} (d : Z → Z → ℝ) (x y : Z) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    coneDist d (.pt x r hr) (.pt y s hs) ^ 2 =
      r ^ 2 + s ^ 2 - 2 * r * s * cos (min (d x y) Real.pi) := by
  rw [cd_pt]
  apply sq_sqrt
  have h1 := cos_le_one (min (d x y) Real.pi)
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hr hs).le
  nlinarith [sq_nonneg (r - s)]

theorem cone_nonneg {Z : Type} (d : Z → Z → ℝ) (P Q : ConePt Z) : 0 ≤ coneDist d P Q := by
  rcases P with _ | ⟨x, r, hr⟩ <;> rcases Q with _ | ⟨y, s, hs⟩
  · exact le_rfl
  · exact hs.le
  · exact hr.le
  · exact sqrt_nonneg _

theorem sq_eq_of {r B : ℝ} (hr : 0 ≤ r) (h : r ^ 2 = B) : r = sqrt B := by
  rw [← h, sqrt_sq hr]

theorem z_bounds (α β c : ℝ) (hα : 0 < α ∧ α < Real.pi) (hβ : 0 < β ∧ β < Real.pi)
    (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    -1 ≤ cos α * cos β + sin α * sin β * c ∧
      cos α * cos β + sin α * sin β * c ≤ 1 := by
  have hs := mul_pos (sinp hα) (sinp hβ)
  have a1 := mul_nonneg hs.le (sub_nonneg.mpr hc2)
  have a2 := mul_nonneg hs.le (by linarith : (0:ℝ) ≤ 1 + c)
  have e1 := sin_sq_add_cos_sq α
  have e2 := sin_sq_add_cos_sq β
  constructor
  · nlinarith [sq_nonneg (cos α + cos β), sq_nonneg (sin α - sin β)]
  · nlinarith [sq_nonneg (cos α - cos β), sq_nonneg (sin α - sin β)]

theorem core (Y : Type) (d : Y → Y → ℝ) (P Q : ConePt (SuspPt Y)) :
    coneDist (suspDist d) P Q =
      sqrt (((polar Y P).1 - (polar Y Q).1) ^ 2 +
        coneDist d (polar Y P).2 (polar Y Q).2 ^ 2) := by
  have hpi := pi_pos
  rcases P with _ | ⟨σ, r, hr⟩ <;> rcases Q with _ | ⟨τ, s, hs⟩
  · show (0:ℝ) = sqrt ((0 - 0) ^ 2 + 0 ^ 2)
    simp
  · rcases τ with _ | _ | ⟨y, β, hβ⟩
    · show s = sqrt ((0 - s) ^ 2 + 0 ^ 2)
      exact sq_eq_of hs.le (by ring)
    · show s = sqrt ((0 - -s) ^ 2 + 0 ^ 2)
      exact sq_eq_of hs.le (by ring)
    · show s = sqrt ((0 - s * cos β) ^ 2 + (s * sin β) ^ 2)
      exact sq_eq_of hs.le (by linear_combination (-s ^ 2) * sin_sq_add_cos_sq β)
  · rcases σ with _ | _ | ⟨x, α, hα⟩
    · show r = sqrt ((r - 0) ^ 2 + 0 ^ 2)
      exact sq_eq_of hr.le (by ring)
    · show r = sqrt ((-r - 0) ^ 2 + 0 ^ 2)
      exact sq_eq_of hr.le (by ring)
    · show r = sqrt ((r * cos α - 0) ^ 2 + (r * sin α) ^ 2)
      exact sq_eq_of hr.le (by linear_combination (-r ^ 2) * sin_sq_add_cos_sq α)
  · rcases σ with _ | _ | ⟨x, α, hα⟩ <;> rcases τ with _ | _ | ⟨y, β, hβ⟩
    · show sqrt (r ^ 2 + s ^ 2 - 2 * r * s * cos (min 0 Real.pi)) =
        sqrt ((r - s) ^ 2 + 0 ^ 2)
      rw [min_eq_left hpi.le, cos_zero]; congr 1; ring
    · show sqrt (r ^ 2 + s ^ 2 - 2 * r * s * cos (min Real.pi Real.pi)) =
        sqrt ((r - -s) ^ 2 + 0 ^ 2)
      rw [min_self, cos_pi]; congr 1; ring
    · show sqrt (r ^ 2 + s ^ 2 - 2 * r * s * cos (min β Real.pi)) =
        sqrt ((r - s * cos β) ^ 2 + (s * sin β) ^ 2)
      rw [min_eq_left hβ.2.le]; congr 1
      linear_combination (-s ^ 2) * sin_sq_add_cos_sq β
    · show sqrt (r ^ 2 + s ^ 2 - 2 * r * s * cos (min Real.pi Real.pi)) =
        sqrt ((-r - s) ^ 2 + 0 ^ 2)
      rw [min_self, cos_pi]; congr 1; ring
    · show sqrt (r ^ 2 + s ^ 2 - 2 * r * s * cos (min 0 Real.pi)) =
        sqrt ((-r - -s) ^ 2 + 0 ^ 2)
      rw [min_eq_left hpi.le, cos_zero]; congr 1; ring
    · show sqrt (r ^ 2 + s ^ 2 - 2 * r * s * cos (min (Real.pi - β) Real.pi)) =
        sqrt ((-r - s * cos β) ^ 2 + (s * sin β) ^ 2)
      rw [min_eq_left (by linarith [hβ.1]), cos_pi_sub]; congr 1
      linear_combination (-s ^ 2) * sin_sq_add_cos_sq β
    · show sqrt (r ^ 2 + s ^ 2 - 2 * r * s * cos (min α Real.pi)) =
        sqrt ((r * cos α - s) ^ 2 + (r * sin α) ^ 2)
      rw [min_eq_left hα.2.le]; congr 1
      linear_combination (-r ^ 2) * sin_sq_add_cos_sq α
    · show sqrt (r ^ 2 + s ^ 2 - 2 * r * s * cos (min (Real.pi - α) Real.pi)) =
        sqrt ((r * cos α - -s) ^ 2 + (r * sin α) ^ 2)
      rw [min_eq_left (by linarith [hα.1]), cos_pi_sub]; congr 1
      linear_combination (-r ^ 2) * sin_sq_add_cos_sq α
    · have hz := z_bounds α β (cos (min (d x y) Real.pi)) hα hβ
        (neg_one_le_cos _) (cos_le_one _)
      show sqrt (r ^ 2 + s ^ 2 - 2 * r * s * cos (min (arccos
          (cos α * cos β + sin α * sin β * cos (min (d x y) Real.pi)))
          Real.pi)) =
        sqrt ((r * cos α - s * cos β) ^ 2 +
          coneDist d (.pt x (r * sin α) (mul_pos hr (sinp hα)))
            (.pt y (s * sin β) (mul_pos hs (sinp hβ))) ^ 2)
      rw [cd_sq, min_eq_left (arccos_le_pi _), cos_arccos hz.1 hz.2]
      congr 1
      linear_combination (-r ^ 2) * sin_sq_add_cos_sq α + (-s ^ 2) * sin_sq_add_cos_sq β

noncomputable def consE (k : ℕ) : ℝ × EuclideanSpace ℝ (Fin k) ≃ EuclideanSpace ℝ (Fin (k + 1)) where
  toFun p := WithLp.toLp 2 (cons p.1 (fun i => p.2 i) : Fin (k + 1) → ℝ)
  invFun v := (v 0, WithLp.toLp 2 (fun i => v i.succ))
  left_inv p := by
    rcases p with ⟨t, w⟩
    simp
  right_inv v := by
    ext i
    refine cases ?_ ?_ i <;> simp

theorem consE_dist (k : ℕ) (t t' : ℝ) (w w' : EuclideanSpace ℝ (Fin k)) :
    dist (consE k (t, w)) (consE k (t', w')) ^ 2 = (t - t') ^ 2 + dist w w' ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, sum_univ_succ]
  simp [consE, dist_eq, sq_abs]

noncomputable def zeroE (C : Type) : ConePt C ≃ EuclideanSpace ℝ (Fin 0) × ConePt C where
  toFun p := (0, p)
  invFun q := q.2
  left_inv p := rfl
  right_inv q := Prod.ext (Subsingleton.elim _ _) rfl

end P500323

open OMA.S_mo_500323 in
theorem OMA.solution : type_of% @OMA.S_mo_500323.main := by
  intro k
  induction k with
  | zero =>
    intro X _
    refine ⟨P500323.zeroE X, ?_⟩
    intro p q
    show coneDist (@dist X _) p q = sqrt (dist (0 : EuclideanSpace ℝ (Fin 0)) 0 ^ 2 +
      coneDist (@dist X _) p q ^ 2)
    rw [dist_self]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    exact (sqrt_sq (P500323.cone_nonneg _ p q)).symm
  | succ k ih =>
    intro X _
    obtain ⟨e, he⟩ := ih X
    refine ⟨(P500323.polarEquiv (IterSusp k X)).trans ((Equiv.prodCongr (Equiv.refl ℝ) e).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (P500323.consE k) (Equiv.refl _)))), ?_⟩
    intro p q
    have hc := P500323.core (IterSusp k X) (iterSuspDist k dist) p q
    show coneDist (suspDist (iterSuspDist k dist)) p q =
      sqrt (dist (P500323.consE k ((P500323.polar _ p).1, (e (P500323.polar _ p).2).1))
          (P500323.consE k ((P500323.polar _ q).1, (e (P500323.polar _ q).2).1)) ^ 2 +
        coneDist dist (e (P500323.polar _ p).2).2 (e (P500323.polar _ q).2).2 ^ 2)
    rw [hc, P500323.consE_dist, he]
    rw [sq_sqrt (by positivity)]
    congr 1
    ring
