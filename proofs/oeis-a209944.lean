import OMAStatements.S_oeis_a209944
import Mathlib

open Nat Finset Real Fin Fintype
-- Proof of the conjectures in OEIS A209944 (statement by @ivillar).
-- Idea: the subblock condition involves only consecutive rows, so the count is a walk count on rows
-- (transfer matrix). zy counts depend only on the parity of the row sum: even-sum rows (α) have
-- 4 even and 4 odd successors, odd-sum rows (β) have 5 even and 2 odd successors (checked by decide).
-- So N(n) = 5α(n) + 4β(n) with α' = 4α + 4β and β' = 5α + 2β, giving a(n+1) = 20α(n) + 14β(n).
-- The characteristic polynomial t^2 - 6t - 12 has roots 3 ± Real.sqrt(21), which gives the recurrence,
-- the g.f. and the closed form. The e.g.f. follows by writing cosh and sinh through exp and
-- summing the exponential series of exp((3 ± Real.sqrt 21) x).

namespace OMAA209944Helpers

open OMA.S_oeis_a209944

instance (u v : Fin 2 → Fin 3) : Decidable (BlockOK u v) := by unfold BlockOK CW; infer_instance

abbrev R := Fin 2 → Fin 3

/-- Rows are unconstrained. -/
abbrev ok (_r : R) : Prop := True

/-- Consecutive rows r, s: the subblock they form satisfies the condition. -/
abbrev zz (r s : R) : Prop := BlockOK r s

abbrev zy {n : ℕ} (x : Fin (n + 1) → R) : Prop :=
  (∀ i, ok (x i)) ∧ ∀ i : Fin n, zz (x i.castSucc) (x i.succ)

theorem zw (n : ℕ) (r : R) (y : Fin (n + 1) → R) :
    zy (cons r y : Fin (n + 2) → R) ↔ ok r ∧ zz r (y 0) ∧ zy y := by
  simp only [zy, forall_fin_succ, cons_zero, cons_succ, castSucc_zero,
    succ_zero_eq_one, ← succ_castSucc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨h1, ?_, h2, h4⟩
    simpa using h3
  · rintro ⟨h1, h3, h2, h4⟩
    refine ⟨⟨h1, h2⟩, ?_, h4⟩
    simpa using h3

def F (n : ℕ) (s : R) : ℕ := ∑ y : Fin (n + 1) → R, if zy y ∧ y 0 = s then 1 else 0

theorem F_zero (s : R) : F 0 s = if ok s then 1 else 0 := by
  unfold F
  rw [← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  have h : ∀ r : R, (if zy ((Equiv.funUnique (Fin 1) R).symm r) ∧
      (Equiv.funUnique (Fin 1) R).symm r 0 = s then 1 else 0) = if r = s then (if ok s then 1 else 0) else 0 := by
    intro r
    simp only [Equiv.funUnique_symm_apply, zy, IsEmpty.forall_iff, and_true]
    by_cases hr : r = s
    · subst hr; simp
    · simp [hr]
  rw [Finset.sum_congr rfl (fun r _ => h r), Finset.sum_ite_eq']
  simp

theorem F_succ (n : ℕ) (s : R) :
    F (n + 1) s = ∑ t : R, if ok s ∧ zz s t then F n t else 0 := by
  have lhs : F (n + 1) s = ∑ y : Fin (n + 1) → R, if ok s ∧ zz s (y 0) ∧ zy y then 1 else 0 := by
    unfold F
    rw [← (consEquiv (fun _ : Fin (n + 2) => R)).sum_comp, sum_prod_type, sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    have h : ∀ r : R, (if zy ((consEquiv (fun _ : Fin (n + 2) => R)) (r, y)) ∧
        (consEquiv (fun _ : Fin (n + 2) => R)) (r, y) 0 = s then 1 else 0) =
        if r = s then (if ok s ∧ zz s (y 0) ∧ zy y then 1 else 0) else 0 := by
      intro r
      rw [show (consEquiv (fun _ : Fin (n + 2) => R)) (r, y) = (cons r y : Fin (n + 2) → R)
        from rfl]
      simp only [zw, cons_zero]
      by_cases hr : r = s
      · subst hr
        rw [if_pos rfl]
        exact if_congr ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩ rfl rfl
      · rw [if_neg hr, if_neg (show ¬((ok r ∧ zz r (y 0) ∧ zy y) ∧ r = s) from fun h => hr h.2)]
    rw [Finset.sum_congr rfl (fun r _ => h r), Finset.sum_ite_eq', if_pos (mem_univ _)]
  rw [lhs]
  unfold F
  have h2 : ∀ t : R, (if ok s ∧ zz s t then
      ∑ y : Fin (n + 1) → R, (if zy y ∧ y 0 = t then 1 else 0) else 0) =
      ∑ y : Fin (n + 1) → R, if y 0 = t then (if ok s ∧ zz s (y 0) ∧ zy y then 1 else 0) else 0 := by
    intro t
    split_ifs with ht
    · apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y 0 = t
      · subst hy
        rw [if_pos (rfl : y 0 = y 0)]
        exact if_congr ⟨fun h => ⟨ht.1, ht.2, h.1⟩, fun h => ⟨h.2.2, rfl⟩⟩ rfl rfl
      · rw [if_neg hy, if_neg (show ¬(zy y ∧ y 0 = t) from fun h => hy h.2)]
    · symm
      apply Finset.sum_eq_zero
      intro y _
      by_cases hy : y 0 = t
      · subst hy; rw [if_pos rfl, if_neg (fun h => ht ⟨h.1, h.2.1⟩)]
      · rw [if_neg hy]
  rw [Finset.sum_congr rfl (fun t _ => h2 t), sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_ite_eq, if_pos (mem_univ _)]

/-- zy counts from a constant row (α) and from a nonconstant row (β). -/
def α : ℕ → ℕ
  | 0 => 1
  | n + 1 => 4 * α n + 4 * β n
where
  β : ℕ → ℕ
  | 0 => 1
  | n + 1 => 5 * α n + 2 * β n

abbrev Z (t : R) : Prop := ((t 0 : ℕ) + t 1) % 2 = 0

def V (n : ℕ) (s : R) : ℕ := if Z s then α n else α.β n

theorem cA : ∀ s : R, (univ.filter (fun t : R => (ok s ∧ zz s t) ∧ Z t)).card =
    if Z s then 4 else 5 := by decide

theorem cB : ∀ s : R, (univ.filter (fun t : R => (ok s ∧ zz s t) ∧ ¬ Z t)).card =
    if Z s then 4 else 2 := by decide

theorem tA : (univ.filter (fun t : R => True ∧ Z t)).card = 5 := by decide
theorem tB : (univ.filter (fun t : R => True ∧ ¬ Z t)).card = 4 := by decide

theorem zt (n : ℕ) (P : Prop) [Decidable P] (t : R) :
    (if P then V n t else 0) = (if P ∧ Z t then α n else 0) + (if P ∧ ¬ Z t then α.β n else 0) := by
  unfold V
  by_cases h1 : P
  · rw [if_pos h1]
    by_cases h2 : Z t
    · rw [if_pos h2, if_pos (show P ∧ Z t from ⟨h1, h2⟩),
        if_neg (show ¬(P ∧ ¬ Z t) from fun h => h.2 h2)]
      ring
    · rw [if_neg h2, if_neg (show ¬(P ∧ Z t) from fun h => h2 h.2),
        if_pos (show P ∧ ¬ Z t from ⟨h1, h2⟩)]
      ring
  · rw [if_neg h1, if_neg (show ¬(P ∧ Z t) from fun h => h1 h.1),
      if_neg (show ¬(P ∧ ¬ Z t) from fun h => h1 h.1)]

theorem zs (n : ℕ) (P : R → Prop) [DecidablePred P] :
    (∑ t : R, if P t then V n t else 0) =
      (univ.filter (fun t => P t ∧ Z t)).card * α n +
      (univ.filter (fun t => P t ∧ ¬ Z t)).card * α.β n := by
  rw [Finset.sum_congr rfl (fun t _ => zt n (P t) t), sum_add_distrib,
    sum_ite, sum_ite]
  simp only [Finset.sum_const, sum_const_zero, smul_eq_mul, add_zero, mul_zero]

theorem F_eq (n : ℕ) : ∀ s : R, F n s = V n s := by
  induction n with
  | zero =>
    intro s
    rw [F_zero]
    unfold V
    simp only [ok, if_true]
    split_ifs <;> rfl
  | succ n ih =>
    intro s
    rw [F_succ]
    simp only [ih]
    rw [zs n (fun t => ok s ∧ zz s t), cA s, cB s]
    unfold V
    split_ifs <;> simp [α, α.β]

theorem N_eq (n : ℕ) : N n = 5 * α n + 4 * α.β n := by
  unfold N
  rw [Nat.card_congr (Equiv.subtypeEquivRight
      (p := fun x : Fin (n + 1) → R => ∀ i : Fin n, BlockOK (x i.castSucc) (x i.succ))
      (q := fun y : Fin (n + 1) → R => zy y)
      (fun x => ⟨fun h => ⟨fun _ => trivial, h⟩, fun h => h.2⟩)), card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter]
  have h1 : (∑ x : Fin (n + 1) → R, if zy x then 1 else 0) = ∑ s : R, if True then F n s else 0 := by
    unfold F
    simp only [if_true]
    rw [sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    have hh : ∀ s : R, (if zy y ∧ y 0 = s then 1 else 0) = if y 0 = s then (if zy y then 1 else 0) else 0 := by
      intro s
      by_cases h : y 0 = s
      · rw [if_pos h]; exact if_congr ⟨fun hh => hh.1, fun hh => ⟨hh, h⟩⟩ rfl rfl
      · rw [if_neg h, if_neg (show ¬(zy y ∧ y 0 = s) from fun hh => h hh.2)]
    rw [Finset.sum_congr rfl (fun s _ => hh s), Finset.sum_ite_eq, if_pos (mem_univ _)]
  rw [h1]
  simp only [F_eq]
  rw [zs n (fun _ => True), tA, tB]

theorem zu (n : ℕ) : a (n + 1) = 20 * α n + 14 * α.β n := by
  unfold a
  rw [N_eq, show 5 * α (n + 1) + 4 * α.β (n + 1) = 2 * (20 * α n + 14 * α.β n) by simp only [α, α.β]; ring,
    Nat.mul_div_cancel_left _ (by norm_num)]

theorem zv (n : ℕ) : a (n + 3) = 6 * a (n + 2) + 12 * a (n + 1) := by
  rw [zu, zu, zu]
  simp only [α, α.β]
  ring

theorem zq : a 1 = 34 := by rw [zu]; simp [α, α.β]
theorem zr : a 2 = 258 := by rw [zu]; simp [α, α.β]

theorem zx (k : ℕ) :
    4 * Real.sqrt 21 * (a (k + 1) : ℝ) = (3 - Real.sqrt 21) ^ (k + 1) * (-41 + 9 * Real.sqrt 21) +
      (3 + Real.sqrt 21) ^ (k + 1) * (41 + 9 * Real.sqrt 21) ∧
    4 * Real.sqrt 21 * (a (k + 2) : ℝ) = (3 - Real.sqrt 21) ^ (k + 2) * (-41 + 9 * Real.sqrt 21) +
      (3 + Real.sqrt 21) ^ (k + 2) * (41 + 9 * Real.sqrt 21) := by
  have hs : Real.sqrt 21 * Real.sqrt 21 = 21 := mul_self_sqrt (by norm_num)
  have r1 : (3 + Real.sqrt 21) ^ 2 = 6 * (3 + Real.sqrt 21) + 12 := by linear_combination hs
  have r2 : (3 - Real.sqrt 21) ^ 2 = 6 * (3 - Real.sqrt 21) + 12 := by linear_combination hs
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [zq]; push_cast; linear_combination (0 : ℝ) * hs
    · rw [zr]; push_cast; linear_combination (-18 * Real.sqrt 21) * hs
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h : ((a (k + 3) : ℕ) : ℝ) = ((6 * a (k + 2) + 12 * a (k + 1) : ℕ) : ℝ) := by rw [zv]
    push_cast at h
    rw [show k + 1 + 2 = k + 3 from rfl, h]
    obtain ⟨h1, h2⟩ := ih
    linear_combination (6 : ℝ) * h2 + (12 : ℝ) * h1 -
      (3 - Real.sqrt 21) ^ (k + 1) * (-41 + 9 * Real.sqrt 21) * r2 -
      (3 + Real.sqrt 21) ^ (k + 1) * (41 + 9 * Real.sqrt 21) * r1

end OMAA209944Helpers

open OMA.S_oeis_a209944 OMAA209944Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a209944.main := by
  refine ⟨fun n hn => ?_, ?_, fun n hn => ?_, fun x => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega]
    exact zv k
  · rw [G, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    set F' := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
    have e1 : F' * (1 - 6 * PowerSeries.X - 12 * PowerSeries.X ^ 2) =
        F' - PowerSeries.C (6 : ℚ) * (PowerSeries.X ^ 1 * F') -
          PowerSeries.C (12 : ℚ) * (PowerSeries.X ^ 2 * F') := by
      simp only [map_ofNat]
      ring
    have e2 : (2 * PowerSeries.X * (17 + 27 * PowerSeries.X) : PowerSeries ℚ) =
        PowerSeries.C (34 : ℚ) * PowerSeries.X ^ 1 + PowerSeries.C (54 : ℚ) * PowerSeries.X ^ 2 := by
      simp only [map_ofNat]
      ring
    rw [e1, e2]
    ext n
    simp only [F', map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow]
    by_cases hn : n ≤ 2
    · interval_cases n <;> norm_num [zq, zr]
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
      have h := zv j
      have q : ((a (j + 3) : ℕ) : ℚ) = ((6 * a (j + 2) + 12 * a (j + 1) : ℕ) : ℚ) := by rw [h]
      push_cast at q
      simp
      linear_combination q
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h := (zx k).1
    have hs : (0 : ℝ) < Real.sqrt 21 := sqrt_pos.mpr (by norm_num)
    rw [eq_div_iff (by positivity), ← h]
    ring
  · have hs : Real.sqrt 21 * Real.sqrt 21 = 21 := mul_self_sqrt (by norm_num)
    have hs0 : (0 : ℝ) < Real.sqrt 21 := sqrt_pos.mpr (by norm_num)
    have hE : ∀ y : ℝ, HasSum (fun n => y ^ n / (n.factorial : ℝ)) (exp y) := fun y => by
      rw [exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp y
    have h1 := (hE ((3 + Real.sqrt 21) * x)).mul_left ((189 + 41 * Real.sqrt 21) / 84)
    have h2 := (hE ((3 - Real.sqrt 21) * x)).mul_left ((189 - 41 * Real.sqrt 21) / 84)
    have h3 : HasSum (fun n : ℕ => if n = 0 then (-9 / 2 : ℝ) else 0) (-9 / 2) := hasSum_ite_eq 0 _
    have h := (h1.add h2).add h3
    have hf : (fun n => (if n = 0 then (0 : ℝ) else (a n : ℝ)) * x ^ n / (n.factorial : ℝ)) =
        (fun n => (189 + 41 * Real.sqrt 21) / 84 * (((3 + Real.sqrt 21) * x) ^ n / (n.factorial : ℝ)) +
          (189 - 41 * Real.sqrt 21) / 84 * (((3 - Real.sqrt 21) * x) ^ n / (n.factorial : ℝ)) +
          if n = 0 then (-9 / 2 : ℝ) else 0) := by
      funext n
      rcases n with _ | k
      · simp; ring
      · have hk := (zx k).1
        simp only [add_one_ne_zero, if_false, add_zero]
        have ha : (a (k + 1) : ℝ) = (189 + 41 * Real.sqrt 21) / 84 * (3 + Real.sqrt 21) ^ (k + 1) +
            (189 - 41 * Real.sqrt 21) / 84 * (3 - Real.sqrt 21) ^ (k + 1) := by
          have h5 : (4 * Real.sqrt 21) ≠ 0 := by positivity
          apply mul_left_cancel₀ h5
          linear_combination hk - ((41 / 21) * (3 + Real.sqrt 21) ^ (k + 1) -
            (41 / 21) * (3 - Real.sqrt 21) ^ (k + 1)) * hs
        rw [ha, mul_pow, mul_pow]
        ring
    have hv : exp (3 * x) * (189 * cosh (Real.sqrt 21 * x) +
        41 * Real.sqrt 21 * sinh (Real.sqrt 21 * x)) / 42 - 9 / 2 =
        (189 + 41 * Real.sqrt 21) / 84 * exp ((3 + Real.sqrt 21) * x) +
          (189 - 41 * Real.sqrt 21) / 84 * exp ((3 - Real.sqrt 21) * x) + -9 / 2 := by
      have e1 : exp ((3 + Real.sqrt 21) * x) = exp (3 * x) * exp (Real.sqrt 21 * x) := by
        rw [← exp_add]; congr 1; ring
      have e2 : exp ((3 - Real.sqrt 21) * x) =
          exp (3 * x) * exp (-(Real.sqrt 21 * x)) := by
        rw [← exp_add]; congr 1; ring
      rw [e1, e2, cosh_eq, sinh_eq]
      ring
    rw [hf, hv]
    exact h
