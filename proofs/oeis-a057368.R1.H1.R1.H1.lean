import OMAReductions.R_oeis_a057368_R1_H1_R1

open Nat List
-- shorter proof: the kernel searches b in [1, n] for each n with a Bool trial-division test,
-- which is only used in the sound direction (isPrimeB q = true gives q.Prime)

namespace OMA.G2a057368e
def noDiv (q : ℕ) (f d : ℕ) : Bool :=
  rec (fun d => blt q (Nat.mul d d)) (fun _ ih d => cond (blt q (Nat.mul d d)) true
    (!(beq (Nat.mod q d) 0) && ih (succ d))) f d

lemma noDiv_sound (q : ℕ) : ∀ f d, noDiv q f d = true → ∀ m, d ≤ m → m * m ≤ q → ¬ m ∣ q := by
  intro f
  induction f with
  | zero =>
    intro d h m hdm hm
    change blt q (Nat.mul d d) = true at h
    rw [blt_eq] at h
    have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
    change q < d * d at h
    omega
  | succ f ih =>
    intro d h m hdm hm
    change cond (blt q (Nat.mul d d)) true (!(beq (Nat.mod q d) 0) && noDiv q f (succ d)) = true at h
    cases hb : blt q (Nat.mul d d)
    · rw [hb] at h
      simp only [cond_false, Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases lt_or_eq_of_le hdm with hlt | rfl
      · exact ih (d + 1) h.2 m hlt hm
      · intro hd
        rw [show Nat.mod q d = 0 from mod_eq_zero_of_dvd hd] at h
        simp at h
    · rw [blt_eq] at hb
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      change q < d * d at hb
      omega

def isPrimeB (q : ℕ) : Bool := ble 2 q && noDiv q q 2

lemma pB {q : ℕ} (h : isPrimeB q = true) : q.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, ble_eq] at h
  rw [prime_def_le_sqrt]
  exact ⟨h.1, fun m hm hms => noDiv_sound q q 2 h.2 m hm (le_sqrt.mp hms)⟩

def ok (n : ℕ) : Bool := beq (n % 2) 1 || beq n 0 || (range' 1 n).any fun b => isPrimeB (n ^ 2 + b ^ 2)
theorem allc (a k : ℕ) (h : (range' a k).all ok = true) (n : ℕ) (h1 : a ≤ n) (h2 : n < a + k) : ok n = true :=
  all_eq_true.mp h n (mem_range'_1.mpr ⟨h1, h2⟩)
theorem c0 : (range' 0 500).all ok = true := by decide +kernel
theorem c1 : (range' 500 500).all ok = true := by decide +kernel
theorem c2 : (range' 1000 500).all ok = true := by decide +kernel
theorem c3 : (range' 1500 500).all ok = true := by decide +kernel
theorem c4 : (range' 2000 500).all ok = true := by decide +kernel
theorem c5 : (range' 2500 500).all ok = true := by decide +kernel
theorem c6 : (range' 3000 1).all ok = true := by decide +kernel

end OMA.G2a057368e

open OMA.G2a057368e in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a057368_R1_H1_R1.H1 := by
  intro n he h0 hN
  have h2 : ok n = true := by
    rcases lt_or_ge n 500 with hc | hc
    · exact allc 0 500 c0 n (by omega) (by omega)
    rcases lt_or_ge n 1000 with hc | hc
    · exact allc 500 500 c1 n (by omega) (by omega)
    rcases lt_or_ge n 1500 with hc | hc
    · exact allc 1000 500 c2 n (by omega) (by omega)
    rcases lt_or_ge n 2000 with hc | hc
    · exact allc 1500 500 c3 n (by omega) (by omega)
    rcases lt_or_ge n 2500 with hc | hc
    · exact allc 2000 500 c4 n (by omega) (by omega)
    rcases lt_or_ge n 3000 with hc | hc
    · exact allc 2500 500 c5 n (by omega) (by omega)
    exact allc 3000 1 c6 n (by omega) (by omega)
  simp only [ok, Bool.or_eq_true, any_eq_true] at h2
  rcases h2 with (h2 | h2) | ⟨b, hb, h3⟩
  · exact absurd (odd_iff.mpr (eq_of_beq_eq_true h2)) (not_odd_iff_even.mpr he)
  · exact absurd (eq_of_beq_eq_true h2) (by omega)
  have := mem_range'_1.mp hb
  exact ⟨b, by omega, by omega, pB h3⟩

