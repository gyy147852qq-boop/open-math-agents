import OMAReductions.R_oeis_a289760_R1
import Mathlib

-- Step oeis-a289760.R1.H1: the prime 13 has a missing four-sixth-power residue
-- Credit: @gyy147852qq-boop

/-!
`13` has a missing sum of four sixth powers (step `oeis-a289760.R1.H1`)

Target (`reductions/oeis-a289760.R1.lean`):

  def H1 : Prop := 13 ∈ {p : ℕ | p.Prime ∧ HasMissingResidue p}

where `HasMissingResidue m` says that some residue modulo `m` is not a sum of four sixth powers.

Method. `13` is prime, and the residue `5` is missing modulo `13`: a kernel computation over the
`13 ^ 4 = 28561` quadruples of `ZMod 13` shows that no`a ^ 6 + b ^ 6 + c ^ 6 + d ^ 6` equals `5`.
-/

theorem OMA.solution : OMA.R_oeis_a289760_R1.H1 := by
  refine ⟨by norm_num, 5, ?_⟩
  decide
