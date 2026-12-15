import OMAStatements.S_mo_442960

open Nat Finset Function Polynomial
namespace OMA.S_mo_442960.Proof

open Polynomial PowerSeries

section G
variable {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra R A]

lemma gdo_zero : ∀ n : ℕ, IsGrothendieckDiffOp (R := R) n (0 : A →ₗ[R] A)
  | 0 => fun a => by simp
  | n + 1 => fun a => by simpa using gdo_zero n

lemma gdo_add : ∀ (n : ℕ) (D E : A →ₗ[R] A), IsGrothendieckDiffOp n D →
    IsGrothendieckDiffOp n E → IsGrothendieckDiffOp n (D + E)
  | 0 => fun D E hD hE a => by rw [LinearMap.add_comp, LinearMap.comp_add, hD a, hE a]
  | n + 1 => fun D E hD hE a => by
    have := gdo_add n _ _ (hD a) (hE a)
    convert this using 1
    rw [LinearMap.add_comp, LinearMap.comp_add]
    abel

lemma gdo_comp_mulLeft : ∀ (n : ℕ) (D : A →ₗ[R] A) (b : A), IsGrothendieckDiffOp n D →
    IsGrothendieckDiffOp n (D ∘ₗ LinearMap.mulLeft R b)
  | 0 => fun D b hD a => by
    have h : ∀ a y, D (a * y) = a * D y := fun a y => by
      simpa using LinearMap.congr_fun (hD a) y
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, h]
    ring
  | n + 1 => fun D b hD a => by
    have := gdo_comp_mulLeft n _ b (hD a)
    convert this using 1
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sub_apply]
    rw [mul_left_comm]

lemma gdo_mulLeft_comp : ∀ (n : ℕ) (D : A →ₗ[R] A) (b : A), IsGrothendieckDiffOp n D →
    IsGrothendieckDiffOp n (LinearMap.mulLeft R b ∘ₗ D)
  | 0 => fun D b hD a => by
    have h : ∀ a y, D (a * y) = a * D y := fun a y => by
      simpa using LinearMap.congr_fun (hD a) y
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, h]
    ring
  | n + 1 => fun D b hD a => by
    have := gdo_mulLeft_comp n _ b (hD a)
    convert this using 1
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sub_apply]
    ring

end G

variable {R : Type*} [CommRing R]

lemma ndl (p : R[X]) (k : ℕ) :
    ((Polynomial.derivative (R := R))^[k] p).natDegree ≤ p.natDegree := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply]
    exact (ih _).trans ((natDegree_derivative_le p).trans (sub_le _ _))

lemma sa (F : R⟦X⟧) (p : R[X]) {N : ℕ} (hN : p.natDegree + 1 ≤ N) :
    shefferOp F p =
      ∑ k ∈ range N, (PowerSeries.coeff k F) • ((Polynomial.derivative (R := R))^[k] p) := by
  change ∑ k ∈ range (p.natDegree + 1), _ = _
  refine sum_subset (range_mono hN) ?_
  intro k _ hk
  simp only [mem_range, not_lt] at hk
  rw [iterate_derivative_eq_zero hk, smul_zero]

lemma shefferOp_one : shefferOp (1 : R⟦X⟧) = LinearMap.id := by
  refine LinearMap.ext fun p => ?_
  change ∑ k ∈ range (p.natDegree + 1),
    (PowerSeries.coeff k (1 : R⟦X⟧)) • ((Polynomial.derivative (R := R))^[k] p) = p
  rw [sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [PowerSeries.coeff_one, hk]
  · intro h0
    simp at h0

lemma shefferOp_mul (F G : R⟦X⟧) :
    shefferOp (F * G) = shefferOp F ∘ₗ shefferOp G := by
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.comp_apply]
  set N := p.natDegree + 1 with hNdef
  set g : ℕ → ℕ → R[X] := fun i j => (PowerSeries.coeff i F * PowerSeries.coeff j G) •
    ((Polynomial.derivative (R := R))^[i + j] p) with hg
  rw [sa (F * G) p le_rfl, sa G p le_rfl, map_sum]
  have hL : ∑ k ∈ range N,
      (PowerSeries.coeff k (F * G)) • ((Polynomial.derivative (R := R))^[k] p) =
      ∑ k ∈ range N, ∑ i ∈ range (k + 1), g i (k - i) := by
    refine sum_congr rfl fun k _ => ?_
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_smul]
    refine sum_congr rfl fun i hi => ?_
    have : i + (k - i) = k := by simp at hi; omega
    simp only [hg, this]
  have hR : ∑ j ∈ range N,
      shefferOp F ((PowerSeries.coeff j G) • ((Polynomial.derivative (R := R))^[j] p)) =
      ∑ j ∈ range N, ∑ i ∈ range N, g i j := by
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, sa F _
      (Nat.add_le_add_right (ndl p j) 1), Finset.smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_smul, mul_comm (PowerSeries.coeff j G), ← iterate_add_apply]
  rw [hL, hR, sum_range_diag_flip, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  refine sum_subset (range_mono (sub_le _ _)) ?_
  intro j _ hj
  simp only [mem_range, not_lt] at hj
  simp only [hg]
  rw [iterate_derivative_eq_zero (by omega), smul_zero]

lemma sc (F : R⟦X⟧) :
    shefferOp F ∘ₗ Polynomial.derivative (R := R) =
      Polynomial.derivative (R := R) ∘ₗ shefferOp F := by
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.comp_apply]
  have hdeg : (Polynomial.derivative p).natDegree + 1 ≤ p.natDegree + 1 :=
    Nat.add_le_add_right ((Polynomial.natDegree_derivative_le p).trans (Nat.sub_le _ _)) 1
  rw [sa F (Polynomial.derivative p) hdeg]
  change _ = Polynomial.derivative (∑ k ∈ range (p.natDegree + 1),
    (PowerSeries.coeff k F) • ((Polynomial.derivative (R := R))^[k] p))
  rw [map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul, ← iterate_succ_apply, iterate_succ_apply']

lemma ixm (k : ℕ) (p : R[X]) :
    (Polynomial.derivative (R := R))^[k + 1] (Polynomial.X * p) =
      Polynomial.X * (Polynomial.derivative (R := R))^[k + 1] p +
        (k + 1) • (Polynomial.derivative (R := R))^[k] p := by
  induction k with
  | zero =>
    simp [derivative_mul, add_comm]
  | succ k ih =>
    rw [iterate_succ_apply' (f := Polynomial.derivative (R := R)) (k + 1), ih]
    rw [map_add, derivative_mul, Polynomial.derivative_X, one_mul, map_nsmul]
    rw [← iterate_succ_apply' (f := Polynomial.derivative (R := R)) (k + 1)]
    rw [← iterate_succ_apply' (f := Polynomial.derivative (R := R)) k]
    rw [succ_eq_add_one, succ_eq_add_one, succ_nsmul _ (k + 1)]
    abel

lemma shefferOp_X_mul (F : R⟦X⟧) (p : R[X]) :
    shefferOp F (Polynomial.X * p) = Polynomial.X * shefferOp F p +
      shefferOp (PowerSeries.derivative R F) p := by
  have h1 : (Polynomial.X * p).natDegree + 1 ≤ p.natDegree + 1 + 1 := by
    have := natDegree_mul_le (p := (Polynomial.X : R[X])) (q := p)
    have h2 := natDegree_X_le (R := R)
    omega
  rw [sa F _ h1, sa F p (N := p.natDegree + 1 + 1) (by omega),
    sa _ p le_rfl]
  rw [sum_range_succ', sum_range_succ' (fun k => PowerSeries.coeff k F • _)]
  simp only [ixm, iterate_zero, id, mul_sum, smul_add,
    sum_add_distrib, PowerSeries.coeff_derivative, mul_add, mul_smul_comm]
  rw [add_right_comm]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_add, mul_smul, ← cast_smul_eq_nsmul R, cast_add, cast_one]

lemma comm_X (F : R⟦X⟧) :
    shefferOp F ∘ₗ LinearMap.mulLeft R (Polynomial.X : R[X]) -
            LinearMap.mulLeft R (Polynomial.X : R[X]) ∘ₗ shefferOp F =
          shefferOp (PowerSeries.derivative R F) := by
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, shefferOp_X_mul]
  abel

lemma shefferOp_const (P : R[X]) (hP : P.natDegree ≤ 0) (p : R[X]) :
    shefferOp (P : R⟦X⟧) p = P.coeff 0 • p := by
  change ∑ k ∈ range (p.natDegree + 1), _ = _
  rw [sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [coeff_coe, coeff_eq_zero_of_natDegree_lt (by omega), zero_smul]
  · intro h0
    simp at h0

theorem gdo_sheffer : ∀ (n : ℕ) (P : R[X]), P.natDegree ≤ n →
    IsGrothendieckDiffOp n (shefferOp (P : R⟦X⟧))
  | 0, P, h => fun a => by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, shefferOp_const P h]
    rw [mul_smul_comm]
  | n + 1, P, h => fun a => by
    induction a using Polynomial.induction_on with
    | C c =>
      convert gdo_zero (R := R) (A := R[X]) n using 1
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sub_apply,
        LinearMap.zero_apply, C_mul', map_smul, sub_self]
    | add p q hp hq =>
      convert gdo_add _ _ _ hp hq using 1
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sub_apply,
        LinearMap.add_apply, add_mul, map_add]
      abel
    | monomial k c ih =>
      have hdeg : (Polynomial.derivative P).natDegree ≤ n := by
        have := natDegree_derivative_le P
        omega
      convert gdo_add _ _ _ (gdo_comp_mulLeft _ _ Polynomial.X ih)
        (gdo_mulLeft_comp _ _ (Polynomial.C c * Polynomial.X ^ k) (gdo_sheffer n _ hdeg)) using 1
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sub_apply,
        LinearMap.add_apply]
      have e : Polynomial.C c * Polynomial.X ^ (k + 1) * x =
          Polynomial.C c * Polynomial.X ^ k * (Polynomial.X * x) := by ring
      rw [e, shefferOp_X_mul, PowerSeries.derivative_coe]
      ring

lemma lower (A : R⟦X⟧) (n : ℕ) : Polynomial.derivative (shefferOp A (Polynomial.X ^ (n + 1))) =
          ((n + 1 : ℕ) : R) • shefferOp A (Polynomial.X ^ n) := by
  rw [← LinearMap.comp_apply (Polynomial.derivative (R := R)), ← sc,
    LinearMap.comp_apply, derivative_X_pow, C_mul', map_smul]
  simp

lemma lower0 (A : R⟦X⟧) : Polynomial.derivative (shefferOp A 1) = 0 := by
  rw [← LinearMap.comp_apply (Polynomial.derivative (R := R)), ← sc,
    LinearMap.comp_apply, Polynomial.derivative_one, map_zero]

lemma inv1 (A : R⟦X⟧) (hA : PowerSeries.constantCoeff A = 1) :
    shefferOp A ∘ₗ shefferOp (PowerSeries.invOfUnit A 1) = LinearMap.id := by
  rw [← shefferOp_mul, PowerSeries.mul_invOfUnit A 1 (by rw [hA, Units.val_one]), shefferOp_one]

lemma inv2 (A : R⟦X⟧) (hA : PowerSeries.constantCoeff A = 1) :
    shefferOp (PowerSeries.invOfUnit A 1) ∘ₗ shefferOp A = LinearMap.id := by
  rw [← shefferOp_mul, mul_comm, PowerSeries.mul_invOfUnit A 1 (by rw [hA, Units.val_one]),
    shefferOp_one]

lemma raise (A : R⟦X⟧) (hA : PowerSeries.constantCoeff A = 1) (n : ℕ) :
    (shefferOp A ∘ₗ LinearMap.mulLeft R (Polynomial.X : R[X]) ∘ₗ
      shefferOp (PowerSeries.invOfUnit A 1)) (shefferOp A (Polynomial.X ^ n)) =
      shefferOp A (Polynomial.X ^ (n + 1)) := by
  have e2 := LinearMap.congr_fun (inv2 A hA) (Polynomial.X ^ n)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at e2
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, e2, _root_.pow_succ']

lemma raiseFormula (A : R⟦X⟧) (hA : PowerSeries.constantCoeff A = 1) :
    shefferOp A ∘ₗ LinearMap.mulLeft R (Polynomial.X : R[X]) ∘ₗ
      shefferOp (PowerSeries.invOfUnit A 1) = LinearMap.mulLeft R (Polynomial.X : R[X]) +
          shefferOp (PowerSeries.derivative R A * PowerSeries.invOfUnit A 1) := by
  refine LinearMap.ext fun p => ?_
  have e1 := LinearMap.congr_fun (inv1 A hA) p
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at e1
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply, shefferOp_X_mul,
    e1, shefferOp_mul]

lemma raiseComm (A : R⟦X⟧) (hA : PowerSeries.constantCoeff A = 1) (h : R⟦X⟧) :
    shefferOp h ∘ₗ (shefferOp A ∘ₗ LinearMap.mulLeft R (Polynomial.X : R[X]) ∘ₗ
      shefferOp (PowerSeries.invOfUnit A 1)) - (shefferOp A ∘ₗ LinearMap.mulLeft R
        (Polynomial.X : R[X]) ∘ₗ shefferOp (PowerSeries.invOfUnit A 1)) ∘ₗ shefferOp h =
            shefferOp (PowerSeries.derivative R h) := by
  have hc : ∀ (F G : R⟦X⟧) (p : R[X]),
      shefferOp F (shefferOp G p) = shefferOp G (shefferOp F p) := by
    intro F G p
    rw [← LinearMap.comp_apply, ← shefferOp_mul, mul_comm, shefferOp_mul, LinearMap.comp_apply]
  rw [raiseFormula A hA]
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.mulLeft_apply, shefferOp_X_mul, map_add]
  rw [hc h]
  abel

end OMA.S_mo_442960.Proof

open Polynomial PowerSeries OMA.S_mo_442960 OMA.S_mo_442960.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_442960.main := by
  intro R _
  refine ⟨⟨shefferOp_one, shefferOp_mul, sc⟩, ⟨comm_X, gdo_sheffer⟩, ?_⟩
  intro A hA
  exact ⟨lower A, lower0 A, raise A hA, raiseFormula A hA, raiseComm A hA, inv1 A hA, inv2 A hA⟩
