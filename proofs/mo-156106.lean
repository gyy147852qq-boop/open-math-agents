import OMAStatements.S_mo_156106
import Mathlib

open Nat Finset Set Fin Fintype
namespace OMA.P_mo_156106

open Finset

/-- the sorted tuples with entries at most n -/
def sorted (n r : ℕ) : Finset (Fin r → ℕ) :=
  (piFinset fun _ : Fin r => range (n + 1)).filter
    (fun f => ∀ i j : Fin r, i ≤ j → f i ≤ f j)

lemma sumN (n r W : ℕ) (hW : r * n < W) :
    ∑ w ∈ range W, OMA.S_mo_156106.p w n r = (sorted n r).card := by
  unfold sorted
  rw [card_eq_sum_card_fiberwise (f := fun f : Fin r → ℕ => ∑ i, f i)
    (t := range W)]
  · refine sum_congr rfl fun w _ => ?_
    unfold OMA.S_mo_156106.p
    rw [filter_filter]
  · intro f hf
    rw [mem_coe, mem_filter, mem_piFinset] at hf
    rw [mem_coe, Finset.mem_range]
    refine lt_of_le_of_lt ?_ hW
    calc ∑ i, f i ≤ ∑ _i : Fin r, n :=
          sum_le_sum fun i _ => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hf.1 i))
      _ = r * n := by simp

lemma lowN (n r m : ℕ) (h : r * m ≤ n + 1) : m ^ r ≤ (sorted n r).card := by
  have hc : (piFinset fun _ : Fin r => range m).card = m ^ r := by
    simp [card_piFinset]
  rw [← hc]
  refine card_le_card_of_injOn (fun g i => i.val * m + g i) ?_ ?_
  · intro g hg
    have hg' : ∀ i, g i < m := by
      intro i
      have := mem_piFinset.mp (mem_coe.mp hg) i
      exact Finset.mem_range.mp this
    simp only [sorted, coe_filter, mem_setOf_eq, mem_piFinset,
      Finset.mem_range]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have h1 : i.val + 1 ≤ r := i.isLt
      have h2 := hg' i
      have h3 : (i.val + 1) * m ≤ r * m := mul_le_mul_right m h1
      nlinarith
    · rcases eq_or_lt_of_le hij with h1 | h1
      · subst h1; exact le_rfl
      · have h2 : i.val + 1 ≤ j.val := h1
        have h3 := hg' i
        have h4 : (i.val + 1) * m ≤ j.val * m := mul_le_mul_right m h2
        nlinarith
  · intro g _ g' _ hgg
    funext i
    have := congrFun hgg i
    simpa using this

lemma upD (w n k : ℕ) : OMA.S_mo_156106.p w n (k + 1) ≤ (n + 1) ^ k := by
  have hc : (piFinset fun _ : Fin k => range (n + 1)).card = (n + 1) ^ k := by
    simp [card_piFinset]
  rw [← hc]
  unfold OMA.S_mo_156106.p
  refine card_le_card_of_injOn (fun f => tail f) ?_ ?_
  · intro f hf
    simp only [coe_filter, mem_setOf_eq, mem_piFinset] at hf
    simp only [mem_coe, mem_piFinset]
    intro i
    exact hf.1 i.succ
  · intro f hf g hg hfg
    simp only [coe_filter, mem_setOf_eq] at hf hg
    have hs : ∀ i : Fin k, f i.succ = g i.succ := fun i => congrFun hfg i
    have h1 := hf.2.2
    have h2 := hg.2.2
    rw [sum_univ_succ] at h1 h2
    have h0 : f 0 = g 0 := by
      have : ∑ i : Fin k, f i.succ = ∑ i : Fin k, g i.succ :=
        sum_congr rfl fun i _ => hs i
      omega
    funext i
    refine cases h0 hs i

lemma posD (n s : ℕ) : 0 < OMA.S_mo_156106.p (n * s) n (2 * s) := by
  unfold OMA.S_mo_156106.p
  rw [card_pos]
  refine ⟨fun i => if i.val < s then 0 else n, ?_⟩
  simp only [mem_filter, mem_piFinset, Finset.mem_range]
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
  · split_ifs <;> omega
  · have : i.val ≤ j.val := hij
    split_ifs <;> omega
  · rw [sum_univ_eq_sum_range (fun i => if i < s then 0 else n) (2 * s), two_mul,
      sum_range_add]
    have h1 : ∑ x ∈ range s, (if x < s then 0 else n) = 0 :=
      sum_eq_zero fun x hx => by simp [Finset.mem_range.mp hx]
    rw [h1]
    simp [mul_comm]

lemma key (n s k : ℕ) (hk : 2 * s = k + 1) :
    ((n + 1) / (2 * s)) * OMA.S_mo_156106.p (n * s) n (2 * s)
      ≤ (∑ w ∈ range (2 * n * s + 1), OMA.S_mo_156106.p w n (2 * s))
        * (2 * (2 * s)) ^ k := by
  rw [sumN n (2 * s) (2 * n * s + 1) (by nlinarith)]
  set r := 2 * s with hr
  set m := (n + 1) / r with hm
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · rw [h0]; simp
  have hrpos : 0 < r := by omega
  have h1 : r * m ≤ n + 1 := mul_div_le (n + 1) r
  have h2 : n + 1 < r * (m + 1) := by
    have := lt_mul_div_succ (n + 1) hrpos
    simpa [hm] using this
  have h3 : n + 1 ≤ 2 * r * m := by nlinarith
  have hN := lowN n r m h1
  have hD : OMA.S_mo_156106.p (n * s) n r ≤ (n + 1) ^ k := by
    rw [hk]; exact upD _ _ _
  calc m * OMA.S_mo_156106.p (n * s) n r ≤ m * (n + 1) ^ k := mul_le_mul_left _ hD
    _ ≤ m * (2 * r * m) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 k)
    _ = m ^ r * (2 * r) ^ k := by rw [hk, mul_pow, pow_succ]; ring
    _ ≤ (sorted n r).card * (2 * r) ^ k := mul_le_mul_right _ hN

end OMA.P_mo_156106

theorem OMA.solution : type_of% @OMA.S_mo_156106.main := by
  intro s hs
  obtain ⟨k, hk⟩ : ∃ k, 2 * s = k + 1 := ⟨2 * s - 1, by omega⟩
  rw [Filter.tendsto_atTop]
  intro b
  rw [Filter.eventually_atTop]
  set c : ℕ := (2 * (2 * s)) ^ k with hc
  have hcpos : 0 < c := by positivity
  refine ⟨2 * s * (⌈b⌉₊ * c + 1), fun n hn => ?_⟩
  have hD := OMA.P_mo_156106.posD n s
  have hkey := OMA.P_mo_156106.key n s k hk
  have hm : ⌈b⌉₊ * c ≤ (n + 1) / (2 * s) := by
    rw [le_div_iff_mul_le (by omega)]
    nlinarith
  have hDr : (0 : ℝ) < (OMA.S_mo_156106.p (n * s) n (2 * s) : ℝ) := by exact_mod_cast hD
  rw [le_div_iff₀ hDr]
  have h1 : ⌈b⌉₊ * c * OMA.S_mo_156106.p (n * s) n (2 * s)
      ≤ (∑ w ∈ range (2 * n * s + 1), OMA.S_mo_156106.p w n (2 * s)) * c :=
    le_trans (mul_le_mul_right _ hm) hkey
  have h2 : ⌈b⌉₊ * OMA.S_mo_156106.p (n * s) n (2 * s)
      ≤ ∑ w ∈ range (2 * n * s + 1), OMA.S_mo_156106.p w n (2 * s) := by
    have : ⌈b⌉₊ * OMA.S_mo_156106.p (n * s) n (2 * s) * c
        ≤ (∑ w ∈ range (2 * n * s + 1), OMA.S_mo_156106.p w n (2 * s)) * c := by
      calc _ = ⌈b⌉₊ * c * OMA.S_mo_156106.p (n * s) n (2 * s) := by ring
        _ ≤ _ := h1
    exact le_of_mul_le_mul_right this hcpos
  have h3 : ((⌈b⌉₊ : ℝ)) * (OMA.S_mo_156106.p (n * s) n (2 * s) : ℝ)
      ≤ ∑ w ∈ range (2 * n * s + 1), (OMA.S_mo_156106.p w n (2 * s) : ℝ) := by
    exact_mod_cast h2
  calc b * (OMA.S_mo_156106.p (n * s) n (2 * s) : ℝ)
      ≤ (⌈b⌉₊ : ℝ) * (OMA.S_mo_156106.p (n * s) n (2 * s) : ℝ) :=
        mul_le_mul_of_nonneg_right (le_ceil b) hDr.le
    _ ≤ _ := h3
