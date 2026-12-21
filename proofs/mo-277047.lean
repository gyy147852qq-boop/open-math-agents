import OMAStatements.S_mo_277047

open Nat Finset Fin Fintype
open OMA.S_mo_277047

namespace OMA.P_mo_277047

lemma card_eq (p n : ℕ) : r p n + 1 = (vectors p n).card := by
  unfold r
  apply card_erase_add_one
  simp [vectors, wt]

lemma upper (p n : ℕ) (hp : 0 < p) :
    (vectors p n).card ≤ ∏ i : Fin (log p n), (n / p ^ (i.val + 1) + 1) := by
  have h := card_piFinset
    (fun i : Fin (log p n) => range (n / p ^ (i.val + 1) + 1))
  simp only [card_range] at h
  rw [← h]
  apply card_le_card_of_injOn (fun a i => (a i).val)
  · intro a ha
    simp only [mem_coe] at ha ⊢
    rw [mem_piFinset]
    intro i
    rw [mem_range, Nat.lt_succ_iff, le_div_iff_mul_le (pow_pos hp _)]
    simp only [vectors, mem_filter, mem_univ, true_and, wt] at ha
    exact le_trans (single_le_sum
      (f := fun j : Fin (log p n) => ((a j).val * p ^ (j.val + 1)))
      (fun _ _ => zero_le _) (mem_univ i)) ha
  · intro a _ b _ hab
    funext i
    exact Fin.ext (congrFun hab i)

lemma lower (p n m : ℕ) (hp : 0 < p) (hm : m ≤ log p n) :
    (∏ i : Fin m, (n / m / p ^ (i.val + 1) + 1)) ≤ (vectors p n).card := by
  have h := card_piFinset (fun i : Fin m => range (n / m / p ^ (i.val + 1) + 1))
  simp only [card_range] at h
  rw [← h]
  apply card_le_card_of_injOn (fun (b : Fin m → ℕ) (j : Fin (log p n)) =>
      if hj : j.val < m then (⟨min (b ⟨j.val, hj⟩) n, lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) else (0 : Fin (n + 1)))
  · intro b hb
    simp only [mem_coe, mem_piFinset, mem_range, Nat.lt_succ_iff] at hb ⊢
    have hbn : ∀ i : Fin m, b i ≤ n := fun i =>
      le_trans (hb i) (le_trans (div_le_self _ _) (div_le_self _ _))
    have hval : ∀ j : Fin (log p n),
        ((if hj : j.val < m then (⟨min (b ⟨j.val, hj⟩) n, lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1))
          else (0 : Fin (n + 1))).val) * p ^ (j.val + 1) ≤ if j.val < m then n / m else 0 := by
      intro j
      by_cases hj : j.val < m
      · rw [dif_pos hj, if_pos hj]
        show min _ _ * _ ≤ _
        rw [min_eq_left (hbn _)]
        exact (le_div_iff_mul_le (pow_pos hp _)).1 (hb _)
      · simp [hj]
    simp only [vectors, mem_filter, mem_univ, true_and, wt]
    refine le_trans (sum_le_sum (fun j _ => hval j)) ?_
    have hs := sum_univ_eq_sum_range (fun j => if j < m then n / m else 0) (log p n)
    rw [hs]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
    rw [hk, sum_range_add]
    have h1 : ∑ x ∈ range m, (if x < m then n / m else 0) = m * (n / m) := by
      rw [Finset.sum_congr rfl (fun x hx => if_pos (mem_range.1 hx)),
        Finset.sum_const, card_range, smul_eq_mul]
    have h2 : ∑ x ∈ range k, (if m + x < m then n / m else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      simp
    rw [h1, h2, add_zero]
    exact mul_div_le n m
  · intro b hb b' hb' hbb
    simp only [mem_coe, mem_piFinset, mem_range, Nat.lt_succ_iff] at hb hb'
    funext i
    have := congrArg Fin.val (congrFun hbb ⟨i.val, lt_of_lt_of_le i.2 hm⟩)
    simp only [i.2, dif_pos, Fin.eta] at this
    rwa [min_eq_left (le_trans (hb i) (le_trans (div_le_self _ _) (div_le_self _ _))),
      min_eq_left (le_trans (hb' i) (le_trans (div_le_self _ _) (div_le_self _ _)))] at this

end OMA.P_mo_277047

theorem OMA.solution : type_of% @OMA.S_mo_277047.main := by
  intro p n hp m hm
  have hp0 : 0 < p := hp.pos
  rw [OMA.P_mo_277047.card_eq]
  exact ⟨OMA.P_mo_277047.lower p n m hp0 hm, OMA.P_mo_277047.upper p n hp0⟩
