import OMAReductions.R_oeis_a108068_R1
import Mathlib

-- Step oeis-a108068.R1.H1: the value 6 occurs in the sequence A108068
-- Credit: @gyy147852qq-boop

/-!
The value `6` occurs in A108068 (step `oeis-a108068.R1.H1`)

Target (`reductions/oeis-a108068.R1.lean`):

  def H1 : Prop := 6 ∈ Set.range a

where `a n` counts the ordered pairs `(i, j)` of nonnegative integers with `i! * j! = n`.

Method. `a 720 = 6`: the six pairs are `(0,6), (1,6), (3,5), (5,3), (6,0), (6,1)`. Since
`j! ≥ 1`, a solution of `i! * j! = 720` has `i! ≤ 720 < 7!`, hence `i ≤ 6`, and symmetrically
`j ≤ 6`; this shrinks the defining range from `721` to `7` and reduces the claim to a finite
check over `49` pairs, which is done by `interval_cases`.
-/

open OMA.S_oeis_a108068

private lemma fact_le_of_mul {i j : ℕ} (h : Nat.factorial i * Nat.factorial j = 720) :
    Nat.factorial i ≤ 720 := by
  have hj : 1 ≤ Nat.factorial j := Nat.factorial_pos j
  calc Nat.factorial i = Nat.factorial i * 1 := by ring
    _ ≤ Nat.factorial i * Nat.factorial j := Nat.mul_le_mul_left _ hj
    _ = 720 := h

private lemma le_six {i j : ℕ} (h : Nat.factorial i * Nat.factorial j = 720) : i ≤ 6 := by
  by_contra hlt
  push Not at hlt
  have h7 : Nat.factorial 7 ≤ Nat.factorial i := Nat.factorial_le (by omega)
  have h720 : Nat.factorial i ≤ 720 := fact_le_of_mul h
  norm_num [Nat.factorial] at h7
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1600000 in
private lemma pairs :
    ((Finset.range 721 ×ˢ Finset.range 721).filter
        (fun p : ℕ × ℕ => Nat.factorial p.1 * Nat.factorial p.2 = 720))
      = ({(0, 6), (1, 6), (3, 5), (5, 3), (6, 0), (6, 1)} : Finset (ℕ × ℕ)) := by
  ext p
  obtain ⟨i, j⟩ := p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    have hi : i ≤ 6 := le_six hp
    have hj : j ≤ 6 := le_six (i := j) (j := i) (by rw [mul_comm]; exact hp)
    interval_cases i <;> interval_cases j <;> simp_all [Nat.factorial]
  · rintro (h | h | h | h | h | h)
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals norm_num [Nat.factorial]

private lemma card_pairs :
    ((Finset.range 721 ×ˢ Finset.range 721).filter
      (fun p : ℕ × ℕ => Nat.factorial p.1 * Nat.factorial p.2 = 720)).card = 6 := by
  rw [pairs]
  decide

set_option maxRecDepth 1000000 in
theorem OMA.solution : OMA.R_oeis_a108068_R1.H1 := by
  refine ⟨720, ?_⟩
  unfold OMA.S_oeis_a108068.a
  exact card_pairs
