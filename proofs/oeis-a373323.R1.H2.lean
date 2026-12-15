import OMAReductions.R_oeis_a373323_R1

open Nat Finset List
open OMA.S_oeis_a373323

private def Prm (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p

private lemma ppos (n : ℕ) : 0 < Prm n := by
  unfold Prm
  exact prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

private lemma pdent {n p : ℕ} (hp : p.Prime) :
    p ∣ Prm n ↔ p ≤ n := by
  unfold Prm
  rw [Prime.dvd_finsetProd_iff hp.prime]
  constructor
  · rintro ⟨q, hq, hpq⟩
    have hqf := Finset.mem_filter.mp hq
    have heq : p = q := (prime_dvd_prime_iff_eq hp hqf.2).mp hpq
    subst heq
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hqf.1)
  · intro hpn
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_succ_of_le hpn), hp⟩, dvd_rfl⟩

private lemma pfac (n : ℕ) :
    (Prm n).primeFactors = (Finset.range (n + 1)).filter Nat.Prime := by
  ext p
  rw [mem_primeFactors, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    exact ⟨(pdent hp).mp hdvd, hp⟩
  · rintro ⟨hpn, hp⟩
    exact ⟨hp, (pdent hp).mpr hpn, (ppos n).ne'⟩

private lemma le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [foldr_cons]
    rcases mem_cons.mp hx with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

private lemma pker (l : List ℕ) (n : ℕ)
    (hi : l.getD 1 0 ≤ n) (hj : l.getD 0 0 ≤ n) :
    PrimorialKernel (l.getD 1 0 * l.getD 0 0 * Prm n) := by
  intro p q hp hq hpq hqdvd
  by_cases h0 : l.getD 1 0 * l.getD 0 0 = 0
  · rw [h0, zero_mul]
    exact dvd_zero p
  · have hi0 : l.getD 1 0 ≠ 0 := left_ne_zero_of_mul h0
    have hj0 : l.getD 0 0 ≠ 0 := right_ne_zero_of_mul h0
    have hqn : q ≤ n := by
      rcases hq.dvd_mul.mp hqdvd with h12 | h3
      · rcases hq.dvd_mul.mp h12 with h1 | h2
        · exact (le_of_dvd (pos_of_ne_zero hi0) h1).trans hi
        · exact (le_of_dvd (pos_of_ne_zero hj0) h2).trans hj
      · exact (pdent hq).mp h3
    exact dvd_mul_of_dvd_right ((pdent hp).mpr (hpq.trans hqn)) _

private lemma next_spec (l : List ℕ) : 0 < OMA.S_oeis_a373323.next l ∧ OMA.S_oeis_a373323.next l ∉ l := by
  set M := max (max (l.getD 1 0) (l.getD 0 0)) (l.foldr max 0)
  obtain ⟨q₁, hq₁M, hq₁p⟩ := exists_infinite_primes (M + 1)
  obtain ⟨q₂, hq₂q₁, hq₂p⟩ := exists_infinite_primes (q₁ + 1)
  have hnotmem : ∀ q : ℕ, M + 1 ≤ q → q.Prime → Prm q ∉ l := by
    intro q hqM hqp hmem
    have hle1 : Prm q ≤ M := (le_foldr_max hmem).trans (le_max_right _ _)
    have hle2 : q ≤ Prm q :=
      le_of_dvd (ppos q) ((pdent hqp).mpr le_rfl)
    omega
  have hlt_omega : omega (Prm q₁) < omega (Prm q₂) := by
    unfold omega
    rw [pfac, pfac]
    apply card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro p hp
      have hpf := Finset.mem_filter.mp hp
      have hpr := Finset.mem_range.mp hpf.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpf.2⟩
    · intro heq
      have hmem2 : q₂ ∈ (Finset.range (q₂ + 1)).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_succ_self q₂), hq₂p⟩
      rw [← heq] at hmem2
      have hlt2 := Finset.mem_range.mp (Finset.mem_filter.mp hmem2).1
      omega
  have hi_le : l.getD 1 0 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hj_le : l.getD 0 0 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hne : {k : ℕ | 0 < k ∧ k ∉ l ∧
      (omega (l.getD 1 0) = omega (l.getD 0 0) → omega k ≠ omega (l.getD 0 0)) ∧
      PrimorialKernel (l.getD 1 0 * l.getD 0 0 * k)}.Nonempty := by
    by_cases hω : omega (Prm q₁) = omega (l.getD 0 0)
    · refine ⟨Prm q₂, ppos q₂, hnotmem q₂ (by omega) hq₂p, ?_,
        pker l q₂ (by omega) (by omega)⟩
      intro _
      omega
    · refine ⟨Prm q₁, ppos q₁, hnotmem q₁ hq₁M hq₁p, fun _ => hω,
        pker l q₁ (by omega) (by omega)⟩
  have hmem := sInf_mem hne
  exact ⟨hmem.1, hmem.2.1⟩

theorem OMA.solution : OMA.R_oeis_a373323_R1.H2 := fun k => next_spec (terms k)
