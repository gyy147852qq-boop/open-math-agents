import OMAStatements.S_arxiv_2503_13191
import Mathlib

open Finset Function Real
open OMA.S_arxiv_2503_13191

namespace OMA.P_arxiv_2503_13191

variable {E : Type} [Fintype E] [DecidableEq E] {d : ℕ}

/-- Unnormalized weight. -/
noncomputable def w (β : Fin d → ℝ) (s : (E → Bool) → Fin d → ℝ) (x : E → Bool) : ℝ :=
  exp (∑ i, β i * s x i)

/-- The summand of the Stein operator for edge `m`. -/
noncomputable def T (β : Fin d → ℝ) (s : (E → Bool) → Fin d → ℝ) (f : (E → Bool) → ℝ)
    (x : E → Bool) (m : E) : ℝ :=
  S_arxiv_2503_13191.sigmoid (∑ i, β i * (s (update x m true) i - s (update x m false) i)) *
      (f (update x m true) - f (update x m false)) +
    f (update x m false) - f x

theorem sigmoid_eq (L1 L0 : ℝ) :
    S_arxiv_2503_13191.sigmoid (L1 - L0) = exp L1 / (exp L1 + exp L0) := by
  unfold S_arxiv_2503_13191.sigmoid
  rw [neg_sub, exp_sub]
  have h1 := exp_pos L1
  have h0 := exp_pos L0
  field_simp

theorem pair_zero (β : Fin d → ℝ) (s : (E → Bool) → Fin d → ℝ) (f : (E → Bool) → ℝ)
    (m : E) (x : E → Bool) :
    w β s x * T β s f x m +
      w β s (update x m (!x m)) * T β s f (update x m (!x m)) m = 0 := by
  have e1 : ∀ b : Bool, update (update x m (!x m)) m b = update x m b :=
    fun b => update_idem _ _ _
  simp only [T, e1]
  have hsum : ∀ y : E → Bool, ∑ i, β i * (s (update y m true) i -
      s (update y m false) i) =
      (∑ i, β i * s (update y m true) i) - ∑ i, β i * s (update y m false) i := by
    intro y; rw [← sum_sub_distrib]; congr 1; funext i; ring
  rw [hsum, sigmoid_eq]
  set a := exp (∑ i, β i * s (update x m true) i)
  set b := exp (∑ i, β i * s (update x m false) i)
  have ha : 0 < a := exp_pos _
  have hb : 0 < b := exp_pos _
  cases hx : x m
  · -- x is the `false` configuration
    have hx0 : update x m false = x := by
      rw [update_eq_self_iff]; exact hx.symm
    have wx : w β s x = b := by simp only [w, b, hx0]
    have wfx : w β s (update x m (!false)) = a := by simp [w, a]
    rw [wx, wfx, Bool.not_false]
    rw [hx0]
    field_simp
    ring
  · have hx1 : update x m true = x := by
      rw [update_eq_self_iff]; exact hx.symm
    have wx : w β s x = a := by simp only [w, a, hx1]
    have wfx : w β s (update x m (!true)) = b := by simp [w, b]
    rw [wx, wfx, Bool.not_true]
    rw [hx1]
    field_simp
    ring

theorem edge_zero (β : Fin d → ℝ) (s : (E → Bool) → Fin d → ℝ) (f : (E → Bool) → ℝ) (m : E) :
    ∑ x : E → Bool, w β s x * T β s f x m = 0 := by
  let flip : (E → Bool) ≃ (E → Bool) :=
    { toFun := fun x => update x m (!x m)
      invFun := fun x => update x m (!x m)
      left_inv := fun x => by
        simp only [update_self, Bool.not_not, update_idem,
          update_eq_self]
      right_inv := fun x => by
        simp only [update_self, Bool.not_not, update_idem,
          update_eq_self] }
  have h1 : ∑ x : E → Bool, w β s x * T β s f x m =
      ∑ x : E → Bool, w β s (flip x) * T β s f (flip x) m :=
    (Equiv.sum_comp flip (fun x => w β s x * T β s f x m)).symm
  have h2 : ∑ x : E → Bool, (w β s x * T β s f x m + w β s (flip x) * T β s f (flip x) m) = 0 :=
    sum_eq_zero fun x _ => pair_zero β s f m x
  rw [sum_add_distrib, ← h1] at h2
  linarith

end OMA.P_arxiv_2503_13191

open OMA.P_arxiv_2503_13191 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_13191.main := by
  intro E _ _ d β s f
  have : ∀ x : E → Bool, ergmDensity β s x * steinOp β s f x =
      (∑ y : E → Bool, exp (∑ i, β i * s y i))⁻¹ * ∑ m : E, w β s x * T β s f x m := by
    intro x
    unfold ergmDensity steinOp
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    simp only [w, T]
    ring
  rw [sum_congr rfl fun x _ => this x, ← mul_sum, sum_comm]
  rw [sum_eq_zero fun m _ => edge_zero β s f m, mul_zero]
