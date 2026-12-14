import OMAStatements.S_oeis_a088987

open Nat Set
-- Problem: A088987, primes between consecutive prime-indexed primes.
-- Credit: @bnb9001
-- Idea: the primes strictly between nth m and nth m' are exactly m' - m - 1 primes (prime
-- counting), so between k = prime (k + 1) - prime k - 1, which is odd once both primes are odd.

namespace OMA_A088987_Proof

open Finset OMA.S_oeis_a088987

lemma card_primes_between {m m' : ℕ} (h : m < m') :
    {p : ℕ | p.Prime ∧ nth Nat.Prime m < p ∧ p < nth Nat.Prime m'}.ncard = m' - m - 1 := by
  set a := nth Nat.Prime m
  set b := nth Nat.Prime m'
  have hab : a < b := nth_strictMono infinite_setOfPred_prime h
  have hset : {p : ℕ | p.Prime ∧ a < p ∧ p < b} = ↑((Finset.Ico (a + 1) b).filter Nat.Prime) := by
    ext p
    simp only [mem_ofPred_eq, coe_filter, Finset.mem_Ico]
    tauto
  rw [hset, ncard_coe_finset]
  have hsplit : (range b).filter Nat.Prime =
      (range (a + 1)).filter Nat.Prime ∪ (Finset.Ico (a + 1) b).filter Nat.Prime := by
    rw [← filter_union, range_eq_Ico, range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (zero_le _) hab]
  have hcb : count Nat.Prime b = m' := count_nth_of_infinite infinite_setOfPred_prime m'
  have hca : #((range (a + 1)).filter Nat.Prime) = m + 1 := by
    rw [← count_eq_card_filter_range, count_succ,
      count_nth_of_infinite infinite_setOfPred_prime m, if_pos (prime_nth_prime m)]
  rw [count_eq_card_filter_range, hsplit, card_union_of_disjoint (disjoint_filter_filter (by
    rw [range_eq_Ico]; exact Ico_disjoint_Ico_consecutive 0 (a + 1) b))] at hcb
  omega

lemma prime_lt {k : ℕ} (hk : 1 ≤ k) : prime k < prime (k + 1) := by
  exact nth_strictMono infinite_setOfPred_prime (by omega)

lemma odd_prime {k : ℕ} (hk : 2 ≤ k) : Odd (prime k) := by
  unfold prime
  rcases (prime_nth_prime (k - 1)).eq_two_or_odd' with h | h
  · exfalso
    have := nth_strictMono infinite_setOfPred_prime (show 0 < k - 1 by omega)
    rw [h, nth_prime_zero_eq_two] at this
    omega
  · exact h

lemma between_eq {k : ℕ} (hk : 1 ≤ k) : between k = prime (k + 1) - prime k - 1 := by
  unfold between ppi
  have h1 : 2 ≤ prime k := (prime_nth_prime _).two_le
  have h2 := prime_lt hk
  conv_lhs => rw [show prime (prime k) = nth Nat.Prime (prime k - 1) from rfl,
    show prime (prime (k + 1)) = nth Nat.Prime (prime (k + 1) - 1) from rfl]
  rw [card_primes_between (by omega)]
  omega

end OMA_A088987_Proof

open OMA_A088987_Proof OMA.S_oeis_a088987 in
theorem OMA.solution : type_of% @OMA.S_oeis_a088987.main := by
  have p1 : prime 1 = 2 := nth_prime_zero_eq_two
  have p2 : prime 2 = 3 := nth_prime_one_eq_three
  have p3 : prime 3 = 5 := nth_prime_two_eq_five
  refine ⟨by simp [ppi, p1, p2], by simp [ppi, p2, p3], ?_, ?_⟩
  · rw [between_eq le_rfl, p1, p2]
  · intro k hk
    rw [between_eq (by omega)]
    obtain ⟨x, hx⟩ := odd_prime hk
    obtain ⟨y, hy⟩ := odd_prime (show 2 ≤ k + 1 by omega)
    have := prime_lt (show 1 ≤ k by omega)
    exact ⟨y - x - 1, by omega⟩
