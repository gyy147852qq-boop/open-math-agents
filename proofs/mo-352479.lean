import OMAStatements.S_mo_352479
import Mathlib

open Nat Finset Fintype
namespace OMA.MO352479

open CategoryTheory

universe w

variable {C : Type} [Category.{w} C] [Fintype C] [∀ A B : C, Fintype (A ⟶ B)]

def ht (A : C) : ℕ := ∑ D : C, (if 0 < card (D ⟶ A) then 1 else 0)

theorem ht_lt (hacyc : ∀ A B : C, Nonempty (A ⟶ B) → Nonempty (B ⟶ A) → A = B) (A B : C)
    (hAB : A ≠ B) (f : A ⟶ B) : ht A < ht B := by
  unfold ht
  apply sum_lt_sum
  · intro D _
    by_cases hD : 0 < card (D ⟶ A)
    · obtain ⟨g⟩ := card_pos_iff.mp hD
      have hB : 0 < card (D ⟶ B) := card_pos_iff.mpr ⟨g ≫ f⟩
      rw [if_pos hD, if_pos hB]
    · rw [if_neg hD]
      exact zero_le _
  · refine ⟨B, mem_univ B, ?_⟩
    have h1 : ¬ 0 < card (B ⟶ A) :=
      fun h => hAB (hacyc A B ⟨f⟩ (card_pos_iff.mp h))
    have h2 : 0 < card (B ⟶ B) := card_pos_iff.mpr ⟨𝟙 B⟩
    rw [if_neg h1, if_pos h2]
    exact zero_lt_one

theorem pos (hacyc : ∀ A B : C, Nonempty (A ⟶ B) → Nonempty (B ⟶ A) → A = B)
    (S : Finset C) (v : C → ℝ) (hv : ∃ A ∈ S, v A ≠ 0) :
    0 < ∑ A ∈ S, ∑ B ∈ S, v A * v B *
        (∑ D : C, (card (D ⟶ A) : ℝ) * (card (D ⟶ B) : ℝ)) := by
  classical
  have key : ∑ A ∈ S, ∑ B ∈ S, v A * v B *
        (∑ D : C, (card (D ⟶ A) : ℝ) * (card (D ⟶ B) : ℝ)) =
      ∑ D : C, (∑ A ∈ S, v A * (card (D ⟶ A) : ℝ)) ^ 2 := by
    calc ∑ A ∈ S, ∑ B ∈ S, v A * v B *
          (∑ D : C, (card (D ⟶ A) : ℝ) * (card (D ⟶ B) : ℝ))
        = ∑ A ∈ S, ∑ B ∈ S, ∑ D : C,
            (v A * (card (D ⟶ A) : ℝ)) * (v B * (card (D ⟶ B) : ℝ)) := by
          refine sum_congr rfl (fun A _ => sum_congr rfl (fun B _ => ?_))
          rw [mul_sum]
          exact sum_congr rfl (fun D _ => by ring)
      _ = ∑ A ∈ S, ∑ D : C, ∑ B ∈ S,
            (v A * (card (D ⟶ A) : ℝ)) * (v B * (card (D ⟶ B) : ℝ)) :=
          sum_congr rfl (fun A _ => sum_comm)
      _ = ∑ D : C, ∑ A ∈ S, ∑ B ∈ S,
            (v A * (card (D ⟶ A) : ℝ)) * (v B * (card (D ⟶ B) : ℝ)) :=
          sum_comm
      _ = ∑ D : C, (∑ A ∈ S, v A * (card (D ⟶ A) : ℝ)) ^ 2 := by
          refine sum_congr rfl (fun D _ => ?_)
          first
            | (rw [sq, sum_mul_sum])
            | (rw [sq, sum_mul]
               exact sum_congr rfl (fun A _ => by rw [mul_sum]))
  rw [key]
  obtain ⟨A₁, hA₁S, hvA₁⟩ := hv
  have hT : (S.filter (fun A => v A ≠ 0)).Nonempty :=
    ⟨A₁, mem_filter.mpr ⟨hA₁S, hvA₁⟩⟩
  obtain ⟨A₀, hA₀T, hmax⟩ := exists_max_image (S.filter (fun A => v A ≠ 0)) ht hT
  obtain ⟨hA₀S, hvA₀⟩ := mem_filter.mp hA₀T
  have hsum : ∑ A ∈ S, v A * (card (A₀ ⟶ A) : ℝ) =
      v A₀ * (card (A₀ ⟶ A₀) : ℝ) := by
    apply sum_eq_single_of_mem A₀ hA₀S
    intro A hAS hne
    by_cases hvA : v A = 0
    · rw [hvA, zero_mul]
    · have hcard : card (A₀ ⟶ A) = 0 := by
        by_contra hc
        obtain ⟨f⟩ := card_pos_iff.mp (pos_of_ne_zero hc)
        have h1 := ht_lt hacyc A₀ A (fun e => hne e.symm) f
        have h2 := hmax A (mem_filter.mpr ⟨hAS, hvA⟩)
        omega
      rw [hcard, cast_zero, mul_zero]
  apply sum_pos'
  · intro D _
    exact sq_nonneg _
  · refine ⟨A₀, mem_univ _, ?_⟩
    rw [hsum]
    have hpos : (0 : ℝ) < (card (A₀ ⟶ A₀) : ℝ) := by
      exact_mod_cast card_pos_iff.mpr ⟨𝟙 A₀⟩
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (mul_ne_zero hvA₀ hpos.ne')))

end OMA.MO352479

theorem OMA.solution : type_of% @OMA.S_mo_352479.main := by
  intro C _ _ _ hacyc
  refine ⟨fun A B => sum_congr rfl (fun D _ => mul_comm _ _), ?_⟩
  intro S v hv
  exact OMA.MO352479.pos hacyc S v hv
