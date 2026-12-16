import OMAReductions.R_oeis_a261993_R1
import Mathlib

open Nat Finset Int
namespace OMA.A261993H1Proof

noncomputable def F (i : ℕ) : ℚ := (1 : ℚ) / ((OMA.S_oeis_a261993.prime i : ℚ) - 1)

theorem nthp {k n : ℕ} (hp : n.Prime) (hc : count Nat.Prime n = k) :
    nth Nat.Prime k = n := by
  rw [← hc]
  exact nth_count hp

theorem p1 : OMA.S_oeis_a261993.prime 1 = 2 := by
  show nth Nat.Prime 0 = 2
  exact nthp prime_two (by decide)

theorem p2 : OMA.S_oeis_a261993.prime 2 = 3 := by
  show nth Nat.Prime 1 = 3
  exact nthp prime_three (by decide)

theorem p3 : OMA.S_oeis_a261993.prime 3 = 5 := by
  show nth Nat.Prime 2 = 5
  exact nthp (by norm_num) (by decide)

theorem p4 : OMA.S_oeis_a261993.prime 4 = 7 := by
  show nth Nat.Prime 3 = 7
  exact nthp (by norm_num) (by decide)

theorem p5 : OMA.S_oeis_a261993.prime 5 = 11 := by
  show nth Nat.Prime 4 = 11
  exact nthp (by norm_num) (by decide)

theorem p6 : OMA.S_oeis_a261993.prime 6 = 13 := by
  show nth Nat.Prime 5 = 13
  exact nthp (by norm_num) (by decide)

theorem p18 : OMA.S_oeis_a261993.prime 18 = 61 := by
  show nth Nat.Prime 17 = 61
  exact nthp (by norm_num) (by decide)

theorem F1 : F 1 = 1 := by norm_num [F, p1]
theorem F2 : F 2 = 1 / 2 := by norm_num [F, p2]
theorem F3 : F 3 = 1 / 4 := by norm_num [F, p3]
theorem F4 : F 4 = 1 / 6 := by norm_num [F, p4]
theorem F5 : F 5 = 1 / 10 := by norm_num [F, p5]
theorem F6 : F 6 = 1 / 12 := by norm_num [F, p6]
theorem F18 : F 18 = 1 / 60 := by norm_num [F, p18]

theorem hIcc (a b : ℕ) : Icc a b = Ico a (b + 1) := by
  ext x
  simp only [mem_Icc, mem_Ico]
  omega

theorem s26 : ∑ i ∈ Icc 2 6, F i = 1 / 10 + 1 := by
  rw [hIcc, sum_Ico_eq_sum_range]
  norm_num [sum_range_succ, F2, F3, F4, F5, F6]

theorem s25 : ∑ i ∈ Icc 2 5, F i = 1 / 60 + 1 := by
  rw [hIcc, sum_Ico_eq_sum_range]
  norm_num [sum_range_succ, F2, F3, F4, F5]

theorem s55 : ∑ i ∈ Icc 5 5, F i = 1 / 10 := by
  rw [Icc_self, sum_singleton, F5]

theorem s1818 : ∑ i ∈ Icc 18 18, F i = 1 / 60 := by
  rw [Icc_self, sum_singleton, F18]

theorem s217 : ∑ i ∈ Icc 2 17, F i = ∑ i ∈ Icc 6 18, F i + 1 := by
  have i1 : Icc 2 17 = Ico 2 18 := by
    ext x
    simp only [mem_Icc, mem_Ico]
    omega
  have i2 : Icc 6 18 = Ico 6 19 := by
    ext x
    simp only [mem_Icc, mem_Ico]
    omega
  have e1 : ∑ i ∈ Ico 2 6, F i + ∑ i ∈ Ico 6 18, F i =
      ∑ i ∈ Ico 2 18, F i :=
    sum_Ico_consecutive F (by norm_num) (by norm_num)
  have e2 : ∑ i ∈ Ico 6 19, F i = ∑ i ∈ Ico 6 18, F i + F 18 :=
    sum_Ico_succ_top (by norm_num) F
  have e3 : ∑ i ∈ Ico 2 6, F i = 1 / 60 + 1 := by
    rw [sum_Ico_eq_sum_range]
    norm_num [sum_range_succ, F2, F3, F4, F5]
  rw [i1, i2, e2, ← e1, e3, F18]
  ring

theorem s1b (b : ℕ) (hb : 1 ≤ b) :
    ∑ i ∈ Icc 1 b, F i = ∑ i ∈ Icc 2 b, F i + 1 := by
  have e : ∑ i ∈ Ico 1 (b + 1), F i = F 1 + ∑ i ∈ Ico 2 (b + 1), F i :=
    sum_eq_sum_Ico_succ_bot (by omega) F
  rw [hIcc 1 b, hIcc 2 b, e, F1]
  exact add_comm _ _

end OMA.A261993H1Proof

open OMA.A261993H1Proof in
theorem OMA.solution : OMA.R_oeis_a261993_R1.H1 := by
  intro n hn p hp
  have mem : ∀ c d : ℕ, 1 ≤ c → c ≤ n → 1 ≤ d → d ≤ n →
      ((c, d) = (1, 1) ∨ (2 ≤ c ∧ c ≤ d ∧ (c, d) ≠ (5, 5) ∧ (c, d) ≠ (18, 18) ∧
        (c, d) ≠ (6, 18))) →
      (c, d) ∈ (Icc 1 n ×ˢ Icc 1 n).filter (fun p : ℕ × ℕ =>
        p = (1, 1) ∨
          (2 ≤ p.1 ∧ p.1 ≤ p.2 ∧
            p ≠ (5, 5) ∧ p ≠ (18, 18) ∧ p ≠ (6, 18))) := by
    intro c d h1 h2 h3 h4 h5
    exact mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h1, h2⟩, mem_Icc.mpr ⟨h3, h4⟩⟩, h5⟩
  obtain ⟨a, b⟩ := p
  have hp' := mem_filter.mp hp
  have hprod := mem_product.mp hp'.1
  have ha := mem_Icc.mp hprod.1
  have hb := mem_Icc.mp hprod.2
  have hab : a ≤ b := hp'.2
  change 1 ≤ a ∧ a ≤ n at ha
  change 1 ≤ b ∧ b ≤ n at hb
  show ∃ q : ℕ × ℕ, q ∈ _ ∧
    fract (∑ i ∈ Icc q.1 q.2, F i) = fract (∑ i ∈ Icc a b, F i)
  by_cases h1 : a = 1
  · subst h1
    by_cases hb1 : b = 1
    · subst hb1
      exact ⟨(1, 1), mem 1 1 le_rfl ha.2 le_rfl hb.2 (Or.inl rfl), rfl⟩
    · refine ⟨(2, b), mem 2 b (by norm_num) (by omega) hb.1 hb.2
        (Or.inr ⟨le_rfl, by omega, by simp, by simp, by simp⟩), ?_⟩
      show fract (∑ i ∈ Icc 2 b, F i) = fract (∑ i ∈ Icc 1 b, F i)
      rw [s1b b hb.1, fract_add_one]
  · by_cases e1 : (a, b) = (5, 5)
    · simp only [Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      refine ⟨(2, 6), mem 2 6 (by norm_num) (by omega) (by norm_num) (by omega)
        (Or.inr ⟨le_rfl, by norm_num, by simp, by simp, by simp⟩), ?_⟩
      show fract (∑ i ∈ Icc 2 6, F i) = fract (∑ i ∈ Icc 5 5, F i)
      rw [s26, s55, fract_add_one]
    by_cases e2 : (a, b) = (18, 18)
    · simp only [Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      refine ⟨(2, 5), mem 2 5 (by norm_num) (by omega) (by norm_num) (by omega)
        (Or.inr ⟨le_rfl, by norm_num, by simp, by simp, by simp⟩), ?_⟩
      show fract (∑ i ∈ Icc 2 5, F i) = fract (∑ i ∈ Icc 18 18, F i)
      rw [s25, s1818, fract_add_one]
    by_cases e3 : (a, b) = (6, 18)
    · simp only [Prod.mk.injEq] at e3
      obtain ⟨rfl, rfl⟩ := e3
      refine ⟨(2, 17), mem 2 17 (by norm_num) (by omega) (by norm_num) (by omega)
        (Or.inr ⟨le_rfl, by norm_num, by simp, by simp, by simp⟩), ?_⟩
      show fract (∑ i ∈ Icc 2 17, F i) = fract (∑ i ∈ Icc 6 18, F i)
      rw [s217, fract_add_one]
    · exact ⟨(a, b), mem a b ha.1 ha.2 hb.1 hb.2
        (Or.inr ⟨by omega, hab, e1, e2, e3⟩), rfl⟩
