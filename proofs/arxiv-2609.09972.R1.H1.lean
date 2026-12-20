import OMAReductions.R_arxiv_2609_09972_R1
import Mathlib

open Nat Finset Function ENNReal Int Fin Fintype
/-!
# Proof of step H1 of reduction R1 for arXiv:2609.09972

Proves the self-avoiding path Peierls percolation-extinction criterion on `ℤ^d` (`d ≥ 2`):
if every `n`-step self-avoiding nearest-neighbor walk starting at `0` has joint survival
probability under `clockLaw d` bounded by `C * q ^ n` with `(2 * d - 1) * q < 1`, then
`clockLaw d {w | OriginPercolates w r} = 0`.
-/

namespace OMA.P_arxiv_2609_09972_R1_H1

open OMA.S_arxiv_2609_09972 MeasureTheory Filter Topology Finset
open scoped BigOperators ENNReal NNReal

private def shift {d : ℕ} (x : Site d) (s : Fin d × Bool) : Site d :=
  update x s.1 (x s.1 + if s.2 then 1 else -1)

private lemma shift_nearest {d : ℕ} (x : Site d) (s : Fin d × Bool) :
    Nearest x (shift x s) := by
  unfold Nearest shift
  rw [Finset.sum_eq_single s.1]
  · simp only [update_self]
    cases s.2 <;> simp
  · intro j _ hj
    simp [update_of_ne hj]
  · intro h
    exact absurd (mem_univ s.1) h

private lemma exists_shift_of_nearest {d : ℕ} {x y : Site d} (h : Nearest x y) :
    ∃ s : Fin d × Bool, y = shift x s := by
  unfold Nearest at h
  have hex : ∃ i : Fin d, (x i - y i).natAbs = 1 ∧ ∀ j : Fin d, j ≠ i → (x j - y j).natAbs = 0 := by
    have hpos : ∃ i ∈ (univ : Finset (Fin d)), (x i - y i).natAbs ≠ 0 := by
      by_contra hall
      push Not at hall
      have hz : (∑ i : Fin d, (x i - y i).natAbs) = 0 := sum_eq_zero hall
      omega
    obtain ⟨i, _, hi⟩ := hpos
    have hle : (x i - y i).natAbs ≤ 1 := by
      have := single_le_sum (f := fun j : Fin d => (x j - y j).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    have hi1 : (x i - y i).natAbs = 1 := by omega
    refine ⟨i, hi1, ?_⟩
    intro j hj
    have hsum2 : (x i - y i).natAbs + (x j - y j).natAbs ≤ ∑ k : Fin d, (x k - y k).natAbs := by
      have hpair : ({i, j} : Finset (Fin d)) ⊆ univ := subset_univ _
      have hs := sum_le_sum_of_subset (f := fun k : Fin d => (x k - y k).natAbs) hpair
      rw [sum_pair hj.symm] at hs
      exact hs
    omega
  obtain ⟨i, hi1, hother⟩ := hex
  have hdiff : y i = x i + 1 ∨ y i = x i - 1 := by omega
  rcases hdiff with hplus | hminus
  · refine ⟨(i, true), ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji; simp [shift, hplus]
    · have := hother j hji
      simp [shift, update_of_ne hji]
      omega
  · refine ⟨(i, false), ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji; simp [shift, hminus]; ring
    · have := hother j hji
      simp [shift, update_of_ne hji]
      omega

private lemma nearest_symm {d : ℕ} {x y : Site d} (h : Nearest x y) : Nearest y x := by
  unfold Nearest at h ⊢
  convert h using 1
  refine sum_congr rfl fun i _ => ?_
  have : y i - x i = -(x i - y i) := by ring
  rw [this, natAbs_neg]

private def IsSAW {d n : ℕ} (p : Fin (n + 1) → Site d) : Prop :=
  p 0 = 0 ∧ Injective p ∧ ∀ i j : Fin (n + 1), i.val + 1 = j.val → Nearest (p i) (p j)

private noncomputable def saw (d : ℕ) : (n : ℕ) → Finset (Fin (n + 1) → Site d)
  | 0 => {fun _ => (0 : Site d)}
  | n + 1 => by
      classical
      exact (saw d n).biUnion fun p =>
        ((univ : Finset (Fin d × Bool)).filter fun s =>
          ∀ k : Fin (n + 1), shift (p (last n)) s ≠ p k).image fun s =>
            snoc (α := fun _ => Site d) p (shift (p (last n)) s)

private lemma isSAW_of_mem_saw {d : ℕ} :
    ∀ {n : ℕ} {p : Fin (n + 1) → Site d}, p ∈ saw d n → IsSAW p
  | 0, p, hp => by
      simp only [saw, mem_singleton] at hp
      subst hp
      refine ⟨rfl, fun i j _ => Fin.ext (by omega), fun i j hij => by omega⟩
  | n + 1, p, hp => by
      classical
      simp only [saw, Finset.mem_biUnion, mem_image, mem_filter,
        mem_univ, true_and] at hp
      obtain ⟨q, hq_mem, s, hs_fresh, rfl⟩ := hp
      obtain ⟨hq0, hq_inj, hq_near⟩ := isSAW_of_mem_saw hq_mem
      refine ⟨?_, ?_, ?_⟩
      · simpa [snoc_castSucc] using hq0
      · intro i j
        refine lastCases ?_ (fun i' => ?_) i
        · refine lastCases (fun _ => rfl) (fun j' h => ?_) j
          exfalso
          simp only [snoc_last, snoc_castSucc] at h
          exact hs_fresh j' h
        · refine lastCases (fun h => ?_) (fun j' h => ?_) j
          · exfalso
            simp only [snoc_last, snoc_castSucc] at h
            exact hs_fresh i' h.symm
          · simp only [snoc_castSucc] at h
            exact congrArg castSucc (hq_inj h)
      · intro i j
        refine lastCases ?_ (fun i' => ?_) i
        · intro hij
          have hj := j.isLt
          simp at hij
          omega
        · refine lastCases (fun h => ?_) (fun j' h => ?_) j
          · have hi'_last : i' = last n := Fin.ext (by simp at h ⊢; omega)
            subst hi'_last
            simpa [snoc_castSucc, snoc_last] using shift_nearest (q (last n)) s
          · simp only [snoc_castSucc]
            exact hq_near i' j' (by simpa using h)

private lemma mem_saw_of_isSAW {d : ℕ} :
    ∀ {n : ℕ} {p : Fin (n + 1) → Site d}, IsSAW p → p ∈ saw d n
  | 0, p, ⟨hp0, _, _⟩ => by
      simp only [saw, mem_singleton]
      funext i
      have hi0 : i = 0 := Fin.ext (by omega)
      rw [hi0, hp0]
  | n + 1, p, ⟨hp0, hp_inj, hp_near⟩ => by
      classical
      let q : Fin (n + 1) → Site d := fun i => p i.castSucc
      have hq_saw : IsSAW q := by
        refine ⟨hp0, fun i j hij => castSucc_injective _ (hp_inj hij), ?_⟩
        intro i j hij
        exact hp_near i.castSucc j.castSucc hij
      have hq_mem : q ∈ saw d n := mem_saw_of_isSAW hq_saw
      have hnear_last : Nearest (q (last n)) (p (last (n + 1))) :=
        hp_near (last n).castSucc (last (n + 1)) (by simp)
      obtain ⟨s, hs_eq⟩ := exists_shift_of_nearest hnear_last
      simp only [saw, Finset.mem_biUnion, mem_image, mem_filter,
        mem_univ, true_and]
      refine ⟨q, hq_mem, s, ?_, ?_⟩
      · intro k hk
        rw [← hs_eq] at hk
        have hidx := hp_inj hk
        have : (last (n + 1)).val = k.castSucc.val := congrArg Fin.val hidx
        simp at this
        omega
      · funext i
        refine lastCases ?_ (fun i' => ?_) i
        · simp [snoc_last, hs_eq]
        · simp [snoc_castSucc, q]

private lemma card_saw_one_le (d : ℕ) : (saw d 1).card ≤ 2 * d := by
  classical
  have h1 : (saw d 1).card ≤ ∑ p ∈ saw d 0,
      (((univ : Finset (Fin d × Bool)).filter fun s =>
        ∀ k : Fin 1, shift (p (last 0)) s ≠ p k).image fun s =>
          snoc (α := fun _ => Site d) p (shift (p (last 0)) s)).card :=
    card_biUnion_le
  have h2 : ∀ p ∈ saw d 0,
      (((univ : Finset (Fin d × Bool)).filter fun s =>
        ∀ k : Fin 1, shift (p (last 0)) s ≠ p k).image fun s =>
          snoc (α := fun _ => Site d) p (shift (p (last 0)) s)).card ≤ 2 * d := by
    intro p _
    calc _ ≤ ((univ : Finset (Fin d × Bool)).filter fun s =>
              ∀ k : Fin 1, shift (p (last 0)) s ≠ p k).card := card_image_le
      _ ≤ (univ : Finset (Fin d × Bool)).card := card_filter_le _ _
      _ = 2 * d := by simp [Fintype.card_prod, mul_comm]
  calc (saw d 1).card
      ≤ ∑ _p ∈ saw d 0, (2 * d) := le_trans h1 (sum_le_sum h2)
    _ = 2 * d := by simp [saw]

private lemma card_saw_succ_le (d n : ℕ) :
    (saw d (n + 1)).card ≤ (2 * d) * (2 * d - 1) ^ n := by
  classical
  induction n with
  | zero => simpa using card_saw_one_le d
  | succ m ih =>
      have h1 : (saw d (m + 2)).card ≤ ∑ p ∈ saw d (m + 1),
          (((univ : Finset (Fin d × Bool)).filter fun s =>
            ∀ k : Fin (m + 2), shift (p (last (m + 1))) s ≠ p k).image fun s =>
              snoc (α := fun _ => Site d) p (shift (p (last (m + 1))) s)).card :=
        card_biUnion_le
      have h2 : ∀ p ∈ saw d (m + 1),
          (((univ : Finset (Fin d × Bool)).filter fun s =>
            ∀ k : Fin (m + 2), shift (p (last (m + 1))) s ≠ p k).image fun s =>
              snoc (α := fun _ => Site d) p (shift (p (last (m + 1))) s)).card ≤ 2 * d - 1 := by
        intro p hp
        obtain ⟨_, _, hp_near⟩ := isSAW_of_mem_saw hp
        have hprev : Nearest (p (last (m + 1))) (p (last m).castSucc) :=
          nearest_symm (hp_near (last m).castSucc (last (m + 1)) (by simp))
        obtain ⟨s_back, hs_back⟩ := exists_shift_of_nearest hprev
        set filt := (univ : Finset (Fin d × Bool)).filter fun s =>
          ∀ k : Fin (m + 2), shift (p (last (m + 1))) s ≠ p k
        have hnotmem : s_back ∉ filt := by
          simp only [filt, mem_filter, mem_univ, true_and, not_forall, not_not]
          exact ⟨(last m).castSucc, hs_back.symm⟩
        have hsub : filt ⊆ univ.erase s_back := by
          intro s hs
          exact mem_erase.mpr ⟨fun heq => hnotmem (heq ▸ hs), mem_univ s⟩
        calc _ ≤ filt.card := card_image_le
          _ ≤ (univ.erase s_back).card := card_le_card hsub
          _ = 2 * d - 1 := by
              rw [card_erase_of_mem (mem_univ s_back)]
              simp [Fintype.card_prod, mul_comm]
      calc (saw d (m + 2)).card
          ≤ ∑ _p ∈ saw d (m + 1), (2 * d - 1) := le_trans h1 (sum_le_sum h2)
        _ = (saw d (m + 1)).card * (2 * d - 1) := by simp
        _ ≤ ((2 * d) * (2 * d - 1) ^ m) * (2 * d - 1) := mul_le_mul_right _ ih
        _ = (2 * d) * (2 * d - 1) ^ (m + 1) := by rw [pow_succ, mul_assoc]

theorem main : OMA.R_arxiv_2609_09972_R1.H1 := by
  intro d r C q hd hC hq hslow hbound
  have hle_n : ∀ n : ℕ,
      clockLaw d {w | OriginPercolates w r} ≤
        ENNReal.ofReal ((2 * d : ℝ) * C * q * (((2 * d - 1 : ℕ) : ℝ) * q) ^ n) := by
    intro n
    have hsub : {w | OriginPercolates w r} ⊆
        ⋃ p ∈ saw d (n + 1), {w | ∀ i : Fin (n + 2), Survives w r (p i)} := by
      intro w hw
      obtain ⟨p, hp0, hp_inj, hp_surv, hp_near⟩ := hw (n + 1)
      exact Set.mem_biUnion (mem_saw_of_isSAW ⟨hp0, hp_inj, hp_near⟩) hp_surv
    have hmeas1 : clockLaw d {w | OriginPercolates w r} ≤
        ∑ p ∈ saw d (n + 1), clockLaw d {w | ∀ i : Fin (n + 2), Survives w r (p i)} :=
      le_trans (measure_mono hsub) (measure_biUnion_finset_le _ _)
    have hterm : ∀ p ∈ saw d (n + 1),
        clockLaw d {w | ∀ i : Fin (n + 2), Survives w r (p i)} ≤ ENNReal.ofReal (C * q ^ (n + 1)) := by
      intro p hp
      obtain ⟨hp0, hp_inj, hp_near⟩ := isSAW_of_mem_saw hp
      exact hbound (n + 1) p hp0 hp_inj hp_near
    have hmeas2 :
        (∑ p ∈ saw d (n + 1), clockLaw d {w | ∀ i : Fin (n + 2), Survives w r (p i)}) ≤
        ((saw d (n + 1)).card : ℝ≥0∞) * ENNReal.ofReal (C * q ^ (n + 1)) := by
      calc _ ≤ ∑ _p ∈ saw d (n + 1), ENNReal.ofReal (C * q ^ (n + 1)) := sum_le_sum hterm
        _ = ((saw d (n + 1)).card : ℝ≥0∞) * ENNReal.ofReal (C * q ^ (n + 1)) := by simp
    have hcard_cast : ((saw d (n + 1)).card : ℝ≥0∞) ≤
        ENNReal.ofReal (((2 * d : ℕ) * (2 * d - 1) ^ n : ℕ) : ℝ) := by
      rw [ofReal_natCast]
      exact cast_le.mpr (card_saw_succ_le d n)
    have hprod :
        ENNReal.ofReal (((2 * d : ℕ) * (2 * d - 1) ^ n : ℕ) : ℝ) * ENNReal.ofReal (C * q ^ (n + 1)) =
        ENNReal.ofReal ((2 * d : ℝ) * C * q * (((2 * d - 1 : ℕ) : ℝ) * q) ^ n) := by
      rw [← ofReal_mul (by positivity)]
      congr 1
      push_cast
      rw [mul_pow, pow_succ]
      ring
    calc clockLaw d {w | OriginPercolates w r}
        ≤ ((saw d (n + 1)).card : ℝ≥0∞) * ENNReal.ofReal (C * q ^ (n + 1)) := le_trans hmeas1 hmeas2
      _ ≤ ENNReal.ofReal (((2 * d : ℕ) * (2 * d - 1) ^ n : ℕ) : ℝ) *
            ENNReal.ofReal (C * q ^ (n + 1)) := mul_le_mul_of_nonneg_right hcard_cast zero_le
      _ = ENNReal.ofReal ((2 * d : ℝ) * C * q * (((2 * d - 1 : ℕ) : ℝ) * q) ^ n) := hprod
  have htend_real :
      Tendsto (fun n : ℕ => (2 * d : ℝ) * C * q * (((2 * d - 1 : ℕ) : ℝ) * q) ^ n) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => (((2 * d - 1 : ℕ) : ℝ) * q) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hslow
    simpa using hpow.const_mul ((2 * d : ℝ) * C * q)
  have htend_enn :
      Tendsto (fun n : ℕ => ENNReal.ofReal ((2 * d : ℝ) * C * q * (((2 * d - 1 : ℕ) : ℝ) * q) ^ n))
        atTop (𝓝 0) := by
    simpa [comp_def, ofReal_zero] using (continuous_ofReal.tendsto 0).comp htend_real
  exact le_antisymm (ge_of_tendsto htend_enn (Eventually.of_forall hle_n)) zero_le

end OMA.P_arxiv_2609_09972_R1_H1

theorem OMA.solution : OMA.R_arxiv_2609_09972_R1.H1 :=
  OMA.P_arxiv_2609_09972_R1_H1.main
