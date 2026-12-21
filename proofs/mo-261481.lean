import OMAStatements.S_mo_261481

open Nat Finset Real Fin Fintype Matrix
namespace Proof_S_mo_261481

open Matrix

private theorem exists_hadamard (e : ℕ) :
    ∃ H : Matrix (Fin (2 ^ e)) (Fin (2 ^ e)) ℤ, H.IsHadamard := by
  have hTwo : (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℤ).IsHadamard := by
    apply IsHadamard.of_mul_conjTranspose
    · intro i j
      apply Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
      fin_cases i <;> fin_cases j <;> decide
    · ext i j
      rw [conjTranspose_eq_transpose_of_trivial, mul_apply, sum_univ_two,
        Matrix.smul_apply, one_apply]
      fin_cases i <;> fin_cases j <;> decide
    · exact IsRegular.of_ne_zero (by simp)
  induction e with
  | zero =>
    change ∃ H : Matrix (Fin 1) (Fin 1) ℤ, H.IsHadamard
    refine ⟨1, ?_⟩
    constructor
    · intro i j
      have : i = j := Subsingleton.elim _ _
      rw [one_apply, if_pos this]
      exact one_mem _
    · simp
    · simp
  | succ e ih =>
    obtain ⟨H, hH⟩ := ih
    let eqv : Fin (2 ^ e) × Fin 2 ≃ Fin (2 ^ (e + 1)) :=
      finProdFinEquiv.trans (finCongr (pow_succ 2 e).symm)
    exact ⟨_, (hH.kronecker hTwo).reindex eqv eqv⟩

private def digit (b p i : ℕ) : ℕ := (p / b ^ i) % b

private theorem digit_succ (b p i : ℕ) : digit b p (i + 1) = digit b (p / b) i := by
  simp only [digit, Nat.div_div_eq_div_mul, pow_succ']

/-- The first column records digits, and the superdiagonal implements multiplication by the base. -/
private def zz (b p n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if j.val = 0 then (digit b p i.val : ℤ)
    else if i.val = j.val then 1 else if i.val + 1 = j.val then -(b : ℤ) else 0

private theorem radix_minor_zero (b p n : ℕ) :
    ((zz b p (n + 1)).submatrix Fin.succ Fin.succ).det = 1 := by
  have hTri : ((zz b p (n + 1)).submatrix Fin.succ Fin.succ).IsUpperTriangular := by
    intro i j hij
    have hlt : j.val < i.val := hij
    simp only [submatrix_apply, zz, val_succ]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [det_of_isUpperTriangular hTri]
  simp [zz]

private theorem radix_minor_one (b p n : ℕ) :
    (zz b p (n + 2)).submatrix Fin.succ (succAbove 1) =
    zz b (p / b) (n + 1) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [zz, digit_succ]
  · have hj : (1 : Fin (n + 2)) ≤ j.succ.castSucc := by
      change 1 ≤ j.val + 1
      omega
    rw [submatrix_apply, succAbove_of_le_castSucc _ _ hj]
    simp [zz]

private theorem radix_det (b p n : ℕ) (hp : p < b ^ (n + 1)) :
    (zz b p (n + 1)).det = (p : ℤ) := by
  induction n generalizing p with
  | zero =>
    rw [det_fin_one]
    have hp' : p < b := by simpa using hp
    simp [zz, digit, mod_eq_of_lt hp']
  | succ n ih =>
    have hdiv : p / b < b ^ (n + 1) := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hp)
    rw [det_succ_row_zero, sum_univ_succ, sum_univ_succ]
    have hMinor := congrArg det (radix_minor_one b p n)
    simp only [succ_zero_eq_one, hMinor, ih _ hdiv]
    have hz (j : Fin n) : zz b p (n + 2) 0 j.succ.succ = 0 := by
      simp [zz]
    simp only [hz, mul_zero, zero_mul, sum_const_zero, add_zero]
    norm_num [zz, digit]
    rw [radix_minor_zero b p (n + 1), mul_one]
    exact_mod_cast mod_add_div p b

private theorem sum_digit_indicator {b d : ℕ} (hd : d < b) :
    (∑ l : Fin b, if l.val < d then (1 : ℤ) else 0) = (d : ℤ) := by
  let d' : Fin b := ⟨d, hd⟩
  have hfilter : (univ.filter fun l : Fin b => l.val < d) = Iio d' := by
    ext l
    simp [d', lt_def]
  rw [sum_boole, hfilter, Fin.card_Iio]

private def previous {b : ℕ} (j : Fin b) : Fin b :=
  ⟨j.val - 1, lt_of_le_of_lt (sub_le _ _) j.isLt⟩

/-- A Schur complement implements the radix matrix using entries of magnitude at most one. -/
private theorem bounded_matrix (e p : ℕ) (hp : p < (2 ^ e) ^ (2 ^ e)) :
    ∃ M : Matrix (Fin (3 * 2 ^ e)) (Fin (3 * 2 ^ e)) ℤ,
      (∀ i j, |M i j| ≤ 1) ∧ M.det = (p : ℤ) := by
  obtain ⟨H, hH⟩ := exists_hadamard e
  let b := 2 ^ e
  change Matrix (Fin b) (Fin b) ℤ at H
  have hb : 0 < b := pow_pos (by decide) _
  have hDigit (i : Fin b) : digit b p i.val < b := mod_lt _ hb
  have hEntry (i j : Fin b) : |H i j| ≤ 1 := by
    rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j) with h | h <;> simp [h]
  -- The first summand supplies the base and the second counts the digits.
  let X : Matrix (Fin b) (Fin b ⊕ Fin b) ℤ := fun i l =>
    l.elim (H i) (fun l => if l.val < digit b p i.val then 1 else 0)
  let Y : Matrix (Fin b ⊕ Fin b) (Fin b) ℤ := fun l j =>
    l.elim (fun l => if j.val = 0 then 0 else H (previous j) l)
      (fun _ => if j.val = 0 then -1 else 0)
  let Z : Matrix (Fin b) (Fin b) ℤ := fun i j =>
    if j.val = 0 then 0 else if i = j then 1 else 0
  have hComp : Z - X * Y = zz b p b := by
    ext i j
    rw [Matrix.sub_apply, mul_apply, sum_sum_type]
    simp only [X, Y, Z, Sum.elim_inl, Sum.elim_inr, zz]
    by_cases hj : j.val = 0
    · simp only [if_pos hj, mul_zero, sum_const_zero, zero_add, mul_neg,
        mul_one, sum_neg_distrib, zero_sub, neg_neg]
      exact sum_digit_indicator (hDigit i)
    · simp only [if_neg hj, mul_zero, sum_const_zero, add_zero]
      have horth := congrFun (congrFun hH.mul_conjTranspose i) (previous j)
      rw [conjTranspose_eq_transpose_of_trivial, mul_apply,
        Matrix.smul_apply, one_apply, Fintype.card_fin] at horth
      simp only [transpose_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at horth
      rw [horth]
      have hnext : i = previous j ↔ i.val + 1 = j.val := by
        rw [← Fin.val_inj]
        change (i.val = j.val - 1) ↔ _
        omega
      simp only [hnext]
      by_cases hij : i = j
      · simp [hij]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        by_cases hstep : i.val + 1 = j.val <;> simp [hij, hne, hstep, b]
  let eqv : (Fin b ⊕ Fin b) ⊕ Fin b ≃ Fin (3 * b) :=
    ((finSumFinEquiv.sumCongr (Equiv.refl (Fin b))).trans finSumFinEquiv).trans
      (finCongr (by omega))
  refine ⟨reindex eqv eqv (fromBlocks 1 Y X Z), ?_, ?_⟩
  · intro i j
    rw [reindex_apply, submatrix_apply]
    rcases eqv.symm i with i | i <;> rcases eqv.symm j with j | j
    · rw [fromBlocks_apply₁₁, one_apply]
      split <;> simp
    · rw [fromBlocks_apply₁₂]
      cases i <;> dsimp [Y] <;> split <;> simp [hEntry]
    · rw [fromBlocks_apply₂₁]
      cases j <;> dsimp [X]
      · exact hEntry _ _
      · split <;> simp
    · rw [fromBlocks_apply₂₂]
      dsimp only [Z]
      split
      · simp
      · split <;> simp
  · rw [det_reindex_self, det_fromBlocks_one₁₁, hComp]
    obtain ⟨n, hn⟩ := exists_eq_succ_of_ne_zero hb.ne'
    have hDet (l : ℕ) (hl : l = n + 1) (hp' : p < b ^ l) :
        (zz b p l).det = (p : ℤ) := by
      subst l
      exact radix_det b p n hp'
    exact hDet b hn hp

/-- Choose the first dyadic base whose expansion with one digit per row can hold `p`. -/
private theorem choose_base (p : ℕ) (hp : 3 ≤ p) :
    ∃ e : ℕ, p < (2 ^ e) ^ (2 ^ e) ∧
      ((3 * 2 ^ e : ℕ) : ℝ) ≤ 24 * Real.log p / Real.log (Real.log p) := by
  let base (t : ℕ) : ℕ := 2 ^ (t + 1)
  have hBaseTwo (t : ℕ) : 2 ≤ base t :=
    Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show 1 ≤ t + 1 by omega)
  have hExist : ∃ t : ℕ, p < base t ^ base t := by
    have hlt : p < base p := (lt_succ_self p).trans (Nat.lt_pow_self (by decide))
    have hle : base p ^ 1 ≤ base p ^ base p :=
      Nat.pow_le_pow_right (by have := hBaseTwo p; omega) (by have := hBaseTwo p; omega)
    exact ⟨p, hlt.trans_le (by simpa using hle)⟩
  let t := Nat.find hExist
  let b := base t
  have hb : 2 ≤ b := hBaseTwo t
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpOne : 1 < Real.log (p : ℝ) := by
    have h := log_le_log (by norm_num) hpR
    linarith [log_three_gt_d9]
  have hpLog : 0 < Real.log (p : ℝ) := by linarith
  have hbLog : 0 < Real.log (b : ℝ) := log_pos hbR
  have hUpperNat : p < b ^ b := Nat.find_spec hExist
  have hUpper : Real.log (p : ℝ) < (b : ℝ) * Real.log (b : ℝ) := by
    rw [← Real.log_pow]
    apply log_lt_log (by positivity)
    exact_mod_cast hUpperNat
  have hLogLog : Real.log (Real.log (p : ℝ)) ≤ 2 * Real.log (b : ℝ) := by
    have h := log_lt_log hpLog hUpper
    rw [log_mul (by linarith : (b : ℝ) ≠ 0) hbLog.ne'] at h
    linarith [log_le_sub_one_of_pos hbLog]
  have hBound : (3 * (b : ℝ)) * Real.log (Real.log (p : ℝ)) ≤ 24 * Real.log (p : ℝ) := by
    cases ht : t with
    | zero =>
      have hb' : (b : ℝ) = 2 := by norm_num [b, base, ht]
      rw [hb']
      linarith [log_le_sub_one_of_pos hpLog]
    | succ e =>
      let a := base e
      have ha : 2 ≤ a := hBaseTwo e
      have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have hba : b = 2 * a := by simp [b, base, ht, a, pow_succ']
      have hbaR : (b : ℝ) = 2 * (a : ℝ) := by exact_mod_cast hba
      have hLowNat : a ^ a ≤ p := by
        apply le_of_not_gt
        exact Nat.find_min hExist (show e < t by omega)
      have hLow : (a : ℝ) * Real.log (a : ℝ) ≤ Real.log (p : ℝ) := by
        rw [← Real.log_pow]
        apply log_le_log (pow_pos (by linarith) _)
        exact_mod_cast hLowNat
      have hLogBase : Real.log (b : ℝ) ≤ 2 * Real.log (a : ℝ) := by
        rw [hbaR, log_mul (by norm_num) (by linarith : (a : ℝ) ≠ 0)]
        linarith [log_le_log (by norm_num) haR]
      calc
        (3 * (b : ℝ)) * Real.log (Real.log (p : ℝ)) ≤
            6 * ((b : ℝ) * Real.log (b : ℝ)) := by
          calc
            _ ≤ (3 * (b : ℝ)) * (2 * Real.log (b : ℝ)) :=
              mul_le_mul_of_nonneg_left hLogLog (by positivity)
            _ = _ := by ring
        _ ≤ 6 * ((b : ℝ) * (2 * Real.log (a : ℝ))) := by gcongr
        _ = 24 * ((a : ℝ) * Real.log (a : ℝ)) := by rw [hbaR]; ring
        _ ≤ 24 * Real.log (p : ℝ) := by gcongr
  refine ⟨t + 1, hUpperNat, (le_div_iff₀ (log_pos hpOne)).2 ?_⟩
  change ((3 * b : ℕ) : ℝ) * Real.log (Real.log (p : ℝ)) ≤ 24 * Real.log (p : ℝ)
  simpa only [cast_mul, cast_ofNat] using hBound

end Proof_S_mo_261481

theorem OMA.solution : type_of% @OMA.S_mo_261481.main := by
  refine ⟨24, by norm_num, ?_⟩
  intro p _ hp
  obtain ⟨e, he, hDim⟩ := Proof_S_mo_261481.choose_base p hp
  obtain ⟨M, hM, hDet⟩ := Proof_S_mo_261481.bounded_matrix e p he
  exact ⟨3 * 2 ^ e, hDim, M, fun i j => (hM i j).trans (by norm_num), hDet⟩
