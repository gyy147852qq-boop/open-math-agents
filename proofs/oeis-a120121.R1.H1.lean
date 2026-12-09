import OMAReductions.R_oeis_a120121_R1
import Mathlib

-- Step oeis-a120121.R1.H1: 139968 is a digit-totient fixed point
-- Credit: @gyy147852qq-boop

/-!
`139968` is a digit-totient fixed point (step `oeis-a120121.R1.H1`)

Target (`reductions/oeis-a120121.R1.lean`):

  def H1 : Prop := 139968 ∈ {m : ℕ | 0 < m ∧ IsDigitTotientFixedPoint m}

where `IsDigitTotientFixedPoint m` says that `m` equals `φ ((digits of m).prod * (digits of m).sum)`.

Method. The digit product of `139968` is `1·3·9·9·6·8 = 11664` and the digit sum is
`1+3+9+9+6+8 = 36`, so the argument of `Nat.totient` is `11664 · 36 = 419904 = 2^6 · 3^8`.

The point of the proof is to avoid evaluating `Nat.totient` on that numeral directly: its
definition `#{a ∈ range n | n.Coprime a}` would have to enumerate 419904 candidates, which costs
several hundred seconds of kernel time. Instead the value is computed multiplicatively,
`φ (2^6 · 3^8) = φ (2^6) · φ (3^8) = 32 · 4374 = 139968`, using `Nat.totient_mul` (coprimality of
`2^6` and `3^8`) and `Nat.totient_prime_pow_succ` twice. The digits themselves are handled by
kernel evaluation, which is cheap.
-/

theorem OMA.solution : OMA.R_oeis_a120121_R1.H1 := by
  unfold OMA.R_oeis_a120121_R1.H1
  rw [Set.mem_ofPred_eq]
  refine ⟨by norm_num, ?_⟩
  unfold OMA.S_oeis_a120121.IsDigitTotientFixedPoint
  have hd : (Nat.digits 10 139968).prod * (Nat.digits 10 139968).sum = 2 ^ 6 * 3 ^ 8 := by
    decide
  have h2 : Nat.totient (2 ^ 6) = 32 := by
    rw [show (6 : ℕ) = 5 + 1 by norm_num, Nat.totient_prime_pow_succ (by norm_num)]
    norm_num
  have h3 : Nat.totient (3 ^ 8) = 4374 := by
    rw [show (8 : ℕ) = 7 + 1 by norm_num, Nat.totient_prime_pow_succ (by norm_num)]
    norm_num
  have ht : Nat.totient (2 ^ 6 * 3 ^ 8) = 139968 := by
    rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 6) (3 ^ 8)), h2, h3]
  rw [hd]
  exact ht.symm
