import OMAReductions.R_oeis_a088628_R1

open Nat Finset List Multiset
/-!
For each decimal column, skip the first block (to exclude leading zeros) and the
last incomplete block. Every other block provides the same number of copies of
each digit. The sum of the discarded block sizes is O(m), whereas writing the
numbers 1 through m uses on the order of m log m digits.

This proves the digit-profile hypothesis in @anywheredoor's first reduction.
-/

namespace A088628Profile

private def profile (m : ℕ) : Multiset ℕ :=
  (Finset.Icc 1 m).sum (fun i => ofList (Nat.digits 10 i))

private def dc (m : ℕ) := (Nat.digits 10 m).length
private def copies (m j : ℕ) := ((m + 1) / (10 * 10 ^ j) - 1) * 10 ^ j
private def packs (m : ℕ) := ∑ j ∈ Finset.range (dc m), copies m j
private def decimal : Multiset ℕ := ofList (List.range 10)

/-- A list is the sum of its singleton entries, in position order. -/
private theorem entries (l : List ℕ) :
    (ofList l) = ∑ j ∈ Finset.range l.length, ({l.getD j 0} : Multiset ℕ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [length_cons, Finset.sum_range_succ']
    change a ::ₘ (l : Multiset ℕ) = _
    rw [ih]
    simp [add_comm]

private theorem isDigit (n j : ℕ) (h : 10 ^ j ≤ n) : j < dc n :=
  (lt_digits_length_iff (by decide : 1 < 10) n).2 h

private theorem profile_cols (m : ℕ) :
    profile m =
    ∑ j ∈ Finset.range (dc m),
      ∑ i ∈ (Finset.Icc 1 m).filter (fun i => j < dc i),
        ({i / 10 ^ j % 10} : Multiset ℕ) := by
  unfold profile
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [entries]
  have hi' := le_length_digits_le 10 i m (Finset.mem_Icc.mp hi).2
  calc
    _ = ∑ j ∈ Finset.range (dc i), ({i / 10 ^ j % 10} : Multiset ℕ) := by
      exact sum_congr rfl fun j _ => by rw [getD_digits _ _ (by decide)]
    _ = _ := by
      have h := sum_subset (range_mono hi')
        (f := fun j => if j < dc i then ({i / 10 ^ j % 10} : Multiset ℕ) else 0)
        (fun j _ hj => if_neg (fun hh => hj (Finset.mem_range.mpr hh)))
      refine Eq.trans ?_ h
      exact sum_congr rfl fun j hj => (if_pos (Finset.mem_range.mp hj)).symm

/-- Every whole decimal block with a nonzero leading block contributes equally
many copies of each digit to a fixed column. -/
private theorem col_count (m j a : ℕ) (ha : a < 10) :
    copies m j ≤ ((Finset.Icc 1 m).filter (fun i => j < dc i ∧ i / 10 ^ j % 10 = a)).card := by
  let r : ℕ := 10 ^ j
  let q : ℕ := (m + 1) / (10 * r)
  have hr : 0 < r := by dsimp [r]; positivity
  change (q - 1) * r ≤ _
  let f (y : ℕ) := (10 * (y / r + 1) + a) * r + y % r
  have divf (y : ℕ) : f y / r = 10 * (y / r + 1) + a := by
    dsimp [f]
    rw [Nat.mul_comm _ r, mul_add_div hr, div_eq_of_lt (mod_lt _ hr), add_zero]
  have modf (y : ℕ) : f y % r = y % r := by simp [f]
  have lower (y : ℕ) : r ≤ f y := by
    have hpos : 0 < 10 * (y / r + 1) := mul_pos (by decide) (succ_pos _)
    have h1 : 1 ≤ 10 * (y / r + 1) + a := (succ_le_of_lt hpos).trans (le_add_right _ a)
    simpa only [one_mul] using (mul_le_mul_right r h1).trans (le_add_right _ (y % r))

  calc
    _ = (Finset.range ((q - 1) * r)).card := by simp
    _ ≤ _ := by
      apply card_le_card_of_injOn f
      · intro y hy
        have hy' : y / r < q - 1 := (div_lt_iff_lt_mul hr).2 (Finset.mem_range.mp hy)
        have step (t Q : ℕ) (ht : t < Q - 1) : 10 * (t + 1) + a < 10 * Q := by omega
        have hbr := step (y / r) q hy'
        have hf : f y < (10 * r) * q := by
          have h := mul_le_mul_right r (succ_le_of_lt hbr)
          have hmod := mod_lt y hr
          dsimp [f]
          nlinarith
        have hq : (10 * r) * q ≤ m + 1 := by
          rw [mul_comm]
          exact div_mul_le_self _ _
        have hylo := lower y
        have hid : f y / r % 10 = a := by
          rw [divf, mul_add_mod, mod_eq_of_lt ha]
        exact mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, isDigit _ _ hylo, hid⟩
      · intro x _ y _ hxy
        have hdiv : f x / r = f y / r := congrArg (· / r) hxy
        have hmod : f x % r = f y % r := congrArg (· % r) hxy
        rw [divf, divf] at hdiv
        rw [modf, modf] at hmod
        have h : x / r = y / r := by omega
        calc
          x = x % r + r * (x / r) := (mod_add_div _ _).symm
          _ = y % r + r * (y / r) := by rw [h, hmod]
          _ = y := mod_add_div _ _

private theorem many_copies (m : ℕ) : packs m • decimal ≤ profile m := by
  rw [le_iff_count]
  intro a
  rw [count_nsmul]
  by_cases ha : a < 10
  · have hc : decimal.count a = 1 := by simp [decimal, ha]
    rw [hc, mul_one, profile_cols, packs]
    change _ ≤ countAddMonoidHom a _
    rw [map_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [map_sum]
    simp only [show ∀ x, countAddMonoidHom a x = count a x from fun _ => rfl, Multiset.count_singleton]
    rw [sum_boole, Finset.filter_filter]
    simpa [eq_comm] using col_count m j a ha
  · have hc : decimal.count a = 0 := by simp [decimal, ha]
    simp [hc]


/-- The incomplete block and the block containing leading zeros each cost at most
one block per column. Summing this geometric loss gives a linear error in m. -/
private theorem packs_bound (m : ℕ) (hm : 0 < m) :
    (m + 1) * dc m ≤ 10 * packs m + 40 * m := by
  have loss (j : ℕ) : m + 1 ≤ 10 * copies m j + 2 * (10 * 10 ^ j) := by
    let r : ℕ := 10 ^ j
    let q : ℕ := (m + 1) / (10 * r)
    change m + 1 ≤ 10 * ((q - 1) * r) + 2 * (10 * r)
    have hr : 0 < r := by dsimp [r]; positivity
    have hmod := mod_lt (m + 1) (show 0 < 10 * r by positivity)
    have hdiv : (m + 1) % (10 * r) + (10 * r) * q = m + 1 := mod_add_div _ _
    have hq : q ≤ (q - 1) + 1 := by omega
    have hq' := mul_le_mul_left (10 * r) hq
    nlinarith
  have geom (d : ℕ) : (∑ j ∈ Finset.range d, 10 * 10 ^ j) ≤ 2 * 10 ^ d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hbase : 10 ^ dc m ≤ 10 * m := base_pow_length_digits_le 10 m (by decide) hm.ne'
  have hsum : (m + 1) * dc m ≤ 10 * packs m + 2 * (∑ j ∈ Finset.range (dc m), 10 * 10 ^ j) := by
    calc
      _ = ∑ _ ∈ Finset.range (dc m), (m + 1) := by simp [mul_comm]
      _ ≤ ∑ j ∈ Finset.range (dc m), (10 * copies m j + 2 * (10 * 10 ^ j)) :=
        Finset.sum_le_sum fun j _ => loss j
      _ = _ := by simp only [packs, mul_sum, sum_add_distrib]
  have hg := geom (dc m)
  omega

private theorem card_bound (m : ℕ) : (profile m).card ≤ (m + 1) * dc m := by
  rw [profile, card_sum]
  calc
    _ ≤ ∑ _ ∈ Finset.Icc 1 m, dc m := by
      exact Finset.sum_le_sum fun i hi => le_length_digits_le 10 i m (Finset.mem_Icc.mp hi).2
    _ = m * dc m := by simp [card_Icc]
    _ ≤ _ := mul_le_mul_right _ (le_succ _)

private theorem profile_sum (m : ℕ) (hm : m % 3 = 1) : (profile m).sum % 3 = 1 := by
  have hs : (∑ i ∈ Finset.Icc 1 m, i) = ∑ i ∈ Finset.range (m + 1), i := by
    apply sum_subset
    · intro i hi
      have hh := (Finset.mem_Icc.mp hi).2
      exact Finset.mem_range.mpr (lt_succ_of_le hh)
    · intro i hi hnot
      simp only [Finset.mem_range, Finset.mem_Icc] at hi hnot
      omega
  have htwo : (∑ i ∈ Finset.Icc 1 m, i) * 2 = (m + 1) * m := by
    rw [hs, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
  have hmod : ((m + 1) * m) % 3 = 2 := by
    rw [mul_mod, hm, show (m + 1) % 3 = 2 by omega]
  have hv : (∑ i ∈ Finset.Icc 1 m, i) % 3 = 1 := by
    have hh := congrArg (· % 3) htwo
    rw [hmod] at hh
    omega
  have h := ModEq.sum (s := Finset.Icc 1 m)
    (fun i _ => (modEq_digits_sum 3 10 (by decide) i).symm)
  change sumAddMonoidHom (profile m) % 3 = 1
  unfold profile
  rw [map_sum]
  exact (show (∑ i ∈ Finset.Icc 1 m, (Nat.digits 10 i).sum) % 3 = _ from h).trans hv

private theorem profile_digit (m a : ℕ) (ha : a ∈ profile m) : a < 10 := by
  obtain ⟨i, _, hi⟩ := mem_sum.mp ha
  exact digits_lt_base (by decide) hi

/-- Turn the leftovers into a canonical decimal expansion, choosing a nonzero
digit to occupy the leading position. -/
private theorem realize (s : Multiset ℕ) (hd : ∀ a ∈ s, a < 10) (hs : s.sum % 3 = 1) :
    ∃ b : ℕ, 0 < b ∧ b % 3 = 1 ∧ ofList (Nat.digits 10 b) = s := by
  have hn : ∃ a ∈ s, a ≠ 0 := by
    by_contra! h
    have sz : s.sum = 0 := sum_eq_zero (fun a ha => h a ha)
    simp [sz] at hs
  obtain ⟨a, ha, ha0⟩ := hn
  let L := (s.erase a).toList ++ [a]
  have hL : ofList L = s := by
    change (↑((s.erase a).toList ++ [a]) : Multiset ℕ) = s
    rw [← Multiset.coe_add, Multiset.coe_toList, add_comm, Multiset.coe_singleton,
      singleton_add, cons_erase ha]
  let b := ofDigits 10 L
  have hb : Nat.digits 10 b = L := by
    apply digits_ofDigits _ (by decide)
    · intro d hd'
      exact hd d (hL ▸ hd')
    · intro h
      change ((s.erase a).toList ++ [a]).getLast h ≠ 0
      rw [getLast_append_of_ne_nil h (by simp)]
      exact ha0
  have hbL : ofList (Nat.digits 10 b) = s := hb ▸ hL
  have hb3 : b % 3 = 1 := by
    have h := modEq_digits_sum 3 10 (by decide) b
    change b % 3 = (ofList (Nat.digits 10 b)).sum % 3 at h
    exact h.trans (hbL ▸ hs)
  exact ⟨b, by omega, hb3, hbL⟩

private theorem digits_join (b w v : ℕ) (hb : 0 < b) (hv : v < 10 ^ w) :
    Nat.digits 10 (b * 10 ^ w + v) = digitsAppend 10 w v ++ Nat.digits 10 b := by
  let l := digitsAppend 10 w v ++ Nat.digits 10 b
  have he : ofDigits 10 l = b * 10 ^ w + v := by
    have h : ofDigits 10 (digitsAppend 10 w v) = v :=
      (setInvOn_digitsAppend_ofDigits (by decide) w).2 hv
    rw [show l = digitsAppend 10 w v ++ Nat.digits 10 b from rfl, ofDigits_append,
      ofDigits_digits, length_digitsAppend (by decide) w hv, h]
    ac_rfl
  change _ = l
  rw [← he]
  apply digits_ofDigits _ (by decide)
  · intro a ha
    rcases mem_append.mp ha with h | h
    · exact lt_of_mem_digitsAppend (by decide) w a h
    · exact digits_lt_base (by decide) h
  · have hbn : Nat.digits 10 b ≠ [] := by
      intro h
      have hh := ofDigits_digits 10 b
      rw [h] at hh
      exact hb.ne' hh.symm
    intro hl
    rw [getLast_append_of_ne_nil hl hbn]
    exact getLast_digit_ne_zero 10 hb.ne'

private theorem extract : OMA.R_oeis_a088628_R1.H1 := by
  intro k₀ T
  let L := 400 * T + 40 + 10 * k₀
  refine ⟨10 ^ L, ?_⟩
  intro m hm hm3
  have hmpos : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hl := isDigit m L hm
  let k := packs m
  let s := profile m - k • decimal
  have hle : k • decimal ≤ profile m := many_copies m
  have he : s + k • decimal = profile m := tsub_add_cancel_of_le hle
  have hcard : s.card + 10 * k = (profile m).card := by
    have h := congrArg Multiset.card he
    simpa [card_nsmul, decimal, mul_comm k 10] using h
  have hsum : s.sum + 45 * k = (profile m).sum := by
    have h := congrArg sumAddMonoidHom he
    rw [_root_.map_add, _root_.map_nsmul] at h
    change s.sum + k * decimal.sum = _ at h
    rw [show decimal.sum = 45 by decide, mul_comm k 45] at h
    exact h
  have hs3 : s.sum % 3 = 1 := by
    have h := profile_sum m hm3
    rw [← hsum] at h
    omega
  have hloss : s.card ≤ 40 * m := by
    have hp : (m + 1) * dc m ≤ 10 * k + 40 * m := packs_bound m hmpos
    have hc := card_bound m
    omega
  have hlarge : (m + 1) * L ≤ 10 * k + 40 * m :=
    (mul_le_mul_left _ hl.le).trans (packs_bound m hmpos)
  have hk : k₀ ≤ k := by
    dsimp [L] at hlarge
    nlinarith
  have hT : T * s.card ≤ k := by
    have h := mul_le_mul_left T hloss
    dsimp [L] at hlarge
    nlinarith
  obtain ⟨b, hb, hb3, hd⟩ := realize s
    (fun a ha => profile_digit m a (Multiset.mem_of_le (Multiset.sub_le_self ..) ha)) hs3
  refine ⟨k, b, hk, hb, hb3, ?_, ?_⟩
  · have h : (Nat.digits 10 b).length = s.card := congrArg Multiset.card hd
    rw [h]
    exact hT
  · intro v hv hbalanced
    rw [digits_join b _ v hb hv]
    rw [← Multiset.coe_add]
    rw [hbalanced, hd, add_comm]
    exact he
end A088628Profile

theorem OMA.solution : OMA.R_oeis_a088628_R1.H1 :=
  A088628Profile.extract
