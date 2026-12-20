import OMAStatements.S_oeis_a188039

open Nat Set Real Int
namespace OMA.S_oeis_a188039

/-! ### Real.sqrt 2 -/

lemma r_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := mul_self_sqrt (by norm_num)

lemma zv : 0 < Real.sqrt 2 := by positivity

lemma zz : 1 < Real.sqrt 2 := by nlinarith [r_sq, zv]

lemma r_lt : Real.sqrt 2 < 3 / 2 := by nlinarith [r_sq, zv]

lemma unit : (3 + 2 * Real.sqrt 2) * (3 - 2 * Real.sqrt 2) = 1 := by nlinarith [r_sq]

lemma zy : ⌊2 * Real.sqrt 2⌋ = 2 := by
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> nlinarith [zz, r_lt]

/-! ### The zeros of A188038 -/

lemma s_one : s 1 = 1 := by
  unfold s
  have h1 : ⌊((1 : ℕ) : ℝ) * Real.sqrt 2⌋ = 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> nlinarith [zz, r_lt]
  have h2 : ⌊((1 : ℕ) : ℝ) * Real.sqrt 2 - 2 * Real.sqrt 2⌋ = -2 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> nlinarith [zz, r_lt]
  rw [h1, h2, zy]
  norm_num

lemma zw (m : ℕ) :
    s (m + 2) = 0 ↔ fract ((m : ℝ) * Real.sqrt 2) < 3 - 2 * Real.sqrt 2 := by
  unfold s
  have hf0 := fract_nonneg ((m : ℝ) * Real.sqrt 2)
  have hf1 := fract_lt_one ((m : ℝ) * Real.sqrt 2)
  have e1 : ((m + 2 : ℕ) : ℝ) * Real.sqrt 2 - 2 * Real.sqrt 2 = (m : ℝ) * Real.sqrt 2 := by
    push_cast
    ring
  have e2 : ((m + 2 : ℕ) : ℝ) * Real.sqrt 2 = (⌊(m : ℝ) * Real.sqrt 2⌋ : ℝ) +
      (fract ((m : ℝ) * Real.sqrt 2) + 2 * Real.sqrt 2) := by
    rw [← add_assoc, floor_add_fract]
    push_cast
    ring
  rw [e1, e2, floor_intCast_add, zy]
  rcases lt_or_ge (fract ((m : ℝ) * Real.sqrt 2)) (3 - 2 * Real.sqrt 2) with h | h
  · have h2 : ⌊fract ((m : ℝ) * Real.sqrt 2) + 2 * Real.sqrt 2⌋ = 2 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> nlinarith [zz]
    rw [h2]
    exact ⟨fun _ => h, fun _ => by ring⟩
  · have h3 : ⌊fract ((m : ℝ) * Real.sqrt 2) + 2 * Real.sqrt 2⌋ = 3 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> nlinarith [r_lt]
    rw [h3]
    exact ⟨fun h' => by omega, fun h' => absurd h' (not_lt.mpr h)⟩

/-! ### The set {m : frac(m Real.sqrt 2) < 3 - 2 Real.sqrt 2} -/

/-- g(k) = 3k + 2 floor(k Real.sqrt 2); the zeros of A188038 are the g(k) + 2. -/
noncomputable def g (k : ℕ) : ℕ := 3 * k + 2 * ⌊(k : ℝ) * Real.sqrt 2⌋₊

lemma fract_g (k : ℕ) : fract ((g k : ℝ) * Real.sqrt 2) < 3 - 2 * Real.sqrt 2 := by
  have hp0 : (⌊(k : ℝ) * Real.sqrt 2⌋₊ : ℝ) ≤ k * Real.sqrt 2 := floor_le (by positivity)
  have hp1 : (k : ℝ) * Real.sqrt 2 < ⌊(k : ℝ) * Real.sqrt 2⌋₊ + 1 := lt_floor_add_one _
  have hε : 0 < 3 - 2 * Real.sqrt 2 := by linarith [r_lt]
  have hfr : fract ((g k : ℝ) * Real.sqrt 2) =
      (3 - 2 * Real.sqrt 2) * ((k : ℝ) * Real.sqrt 2 - ⌊(k : ℝ) * Real.sqrt 2⌋₊) := by
    rw [fract_eq_iff]
    refine ⟨mul_nonneg hε.le (by linarith), ?_, 4 * k + 3 * ⌊(k : ℝ) * Real.sqrt 2⌋₊, ?_⟩
    · nlinarith [zz]
    · unfold g
      push_cast
      linear_combination (2 * (k : ℝ)) * r_sq
  rw [hfr]
  exact mul_lt_of_lt_one_right hε (by linarith)

lemma exists_g (m : ℕ) (h : fract ((m : ℝ) * Real.sqrt 2) < 3 - 2 * Real.sqrt 2) :
    ∃ k, g k = m := by
  have hγ0 := fract_nonneg ((m : ℝ) * Real.sqrt 2)
  have hdef : (m : ℝ) * Real.sqrt 2 =
      (⌊(m : ℝ) * Real.sqrt 2⌋ : ℝ) + fract ((m : ℝ) * Real.sqrt 2) :=
    (floor_add_fract _).symm
  have hq0 : (⌊(m : ℝ) * Real.sqrt 2⌋ : ℝ) ≤ m * Real.sqrt 2 := floor_le _
  have hm0 : (0 : ℝ) ≤ m := cast_nonneg m
  -- (3m - 2q) r - (3q - 4m) = (3 + 2r) frac(m r), which lies in [0, 1)
  have key : (3 * (m : ℝ) - 2 * ⌊(m : ℝ) * Real.sqrt 2⌋) * Real.sqrt 2 -
      (3 * ⌊(m : ℝ) * Real.sqrt 2⌋ - 4 * (m : ℝ)) =
      (3 + 2 * Real.sqrt 2) * fract ((m : ℝ) * Real.sqrt 2) := by
    rw [show fract ((m : ℝ) * Real.sqrt 2) =
      (m : ℝ) * Real.sqrt 2 - ⌊(m : ℝ) * Real.sqrt 2⌋ by linarith]
    linear_combination (-2 * (m : ℝ)) * r_sq
  have hlt : (3 + 2 * Real.sqrt 2) * fract ((m : ℝ) * Real.sqrt 2) < 1 := by
    have := mul_lt_mul_of_pos_left h (by linarith [zv] : (0 : ℝ) < 3 + 2 * Real.sqrt 2)
    linarith [unit]
  have hge : 0 ≤ (3 + 2 * Real.sqrt 2) * fract ((m : ℝ) * Real.sqrt 2) :=
    mul_nonneg (by linarith [zv]) hγ0
  have hK : 0 ≤ 3 * (m : ℤ) - 2 * ⌊(m : ℝ) * Real.sqrt 2⌋ := by
    have : (2 * ⌊(m : ℝ) * Real.sqrt 2⌋ : ℝ) ≤ 3 * m := by nlinarith [r_lt]
    have h' : 2 * ⌊(m : ℝ) * Real.sqrt 2⌋ ≤ 3 * (m : ℤ) := by exact_mod_cast this
    omega
  have hP : 0 ≤ 3 * ⌊(m : ℝ) * Real.sqrt 2⌋ - 4 * (m : ℤ) := by
    have hKr : (0 : ℝ) ≤ (3 * (m : ℝ) - 2 * ⌊(m : ℝ) * Real.sqrt 2⌋) * Real.sqrt 2 := by
      have : (0 : ℝ) ≤ 3 * (m : ℝ) - 2 * ⌊(m : ℝ) * Real.sqrt 2⌋ := by exact_mod_cast hK
      exact mul_nonneg this zv.le
    have : (-1 : ℝ) < 3 * ⌊(m : ℝ) * Real.sqrt 2⌋ - 4 * (m : ℝ) := by linarith
    have h' : (-1 : ℤ) < 3 * ⌊(m : ℝ) * Real.sqrt 2⌋ - 4 * (m : ℤ) := by exact_mod_cast this
    omega
  obtain ⟨k, hk⟩ := eq_ofNat_of_zero_le hK
  obtain ⟨p, hp⟩ := eq_ofNat_of_zero_le hP
  have hk' : (k : ℝ) = 3 * (m : ℝ) - 2 * ⌊(m : ℝ) * Real.sqrt 2⌋ := by
    have : ((k : ℤ) : ℝ) = ((3 * (m : ℤ) - 2 * ⌊(m : ℝ) * Real.sqrt 2⌋ : ℤ) : ℝ) := by rw [hk]
    push_cast at this
    exact this
  have hp' : (p : ℝ) = 3 * ⌊(m : ℝ) * Real.sqrt 2⌋ - 4 * (m : ℝ) := by
    have : ((p : ℤ) : ℝ) = ((3 * ⌊(m : ℝ) * Real.sqrt 2⌋ - 4 * (m : ℤ) : ℤ) : ℝ) := by rw [hp]
    push_cast at this
    exact this
  have hfl : ⌊(k : ℝ) * Real.sqrt 2⌋₊ = p := by
    rw [floor_eq_iff (by positivity), hk', hp']
    constructor <;> linarith
  refine ⟨k, ?_⟩
  unfold g
  rw [hfl]
  omega

lemma zu : StrictMono g := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold g
  have : ⌊(k : ℝ) * Real.sqrt 2⌋₊ ≤ ⌊((k + 1 : ℕ) : ℝ) * Real.sqrt 2⌋₊ :=
    floor_le_floor (by push_cast; nlinarith [zv])
  omega

lemma zx (n : ℕ) : (1 ≤ n ∧ s n = 0) ↔ ∃ k, g k + 2 = n := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := by
      rcases n with _ | _ | m
      · omega
      · rw [s_one] at h2
        norm_num at h2
      · exact ⟨m, rfl⟩
    obtain ⟨k, hk⟩ := exists_g m ((zw m).mp h2)
    exact ⟨k, by omega⟩
  · rintro ⟨k, rfl⟩
    exact ⟨by omega, (zw (g k)).mpr (fract_g k)⟩

theorem nth_zero_eq (n : ℕ) : nth (fun n => 1 ≤ n ∧ s n = 0) n = g n + 2 := by
  have hmono : StrictMono (fun k => g k + 2) := fun i j hij => by
    have := zu hij
    show g i + 2 < g j + 2
    omega
  have hinf : (ofPred (fun n => 1 ≤ n ∧ s n = 0)).Infinite :=
    infinite_of_injective_forall_mem hmono.injective
      (fun k => show 1 ≤ g k + 2 ∧ s (g k + 2) = 0 from (zx _).mpr ⟨k, rfl⟩)
  have h := nth_comp_of_strictMono (p := fun n => 1 ≤ n ∧ s n = 0) (n := n) hmono
    (fun k hk => by
      obtain ⟨j, hj⟩ := (zx k).mp hk
      exact ⟨j, hj⟩)
    (fun hfi => absurd hfi hinf)
  have htrue : (fun i => 1 ≤ g i + 2 ∧ s (g i + 2) = 0) = fun _ => True := by
    funext i
    exact propext ⟨fun _ => trivial, fun _ => (zx _).mpr ⟨i, rfl⟩⟩
  simp only [htrue, nth_true] at h
  exact h.symm

theorem conjecture : ∀ n : ℕ, 1 ≤ n → a (1 + n) = f n := by
  intro n _
  unfold a f
  rw [show 1 + n - 1 = n by omega, nth_zero_eq]
  unfold g
  ring

end OMA.S_oeis_a188039

theorem OMA.solution : type_of% @OMA.S_oeis_a188039.main :=
  OMA.S_oeis_a188039.conjecture
