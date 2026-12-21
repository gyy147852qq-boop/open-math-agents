import OMAStatements.S_mo_150548

open Nat Finset List Function Fintype
open scoped BigOperators

open OMA.S_mo_150548

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

private theorem zv {x y : V → W} : agrees univ x y ↔ x = y := by
  simp [agrees, funext_iff]

private theorem zt {S : Finset V} {i : V} (hi : i ∉ S)
    (x y : V → W) (z : W) :
    agrees (insert i S) y (update x i z) ↔ y i = z ∧ agrees S y x := by
  have H (j : V) (hj : j ∈ S) : j ≠ i := fun e ↦ hi (e ▸ hj)
  constructor
  · intro h
    refine ⟨?_, fun j hj ↦ ?_⟩
    · simpa using h i (mem_insert_self _ _)
    · simpa [update_of_ne (H j hj)] using h j (mem_insert_of_mem hj)
  · rintro ⟨hz,h⟩ j hj
    rcases mem_insert.mp hj with rfl|hj
    · simpa using hz
    · simpa [update_of_ne (H j hj)] using h j hj

private theorem zn (L : Finset (Finset W)) (s : Finset V) : IsLocal (faceFactor L s) := by
  intro x y h
  have E : s.image x = s.image y := image_congr h
  simp [faceFactor,E]

private theorem zp (L : Finset (Finset W)) (M : List (Finset V)) (x : V → W) :
    OMA.S_mo_150548.val (M.map (faceFactor L)) x = if ∀ s ∈ M, s.image x ∈ L then 1 else 0 := by
  induction M with
  | nil => simp [OMA.S_mo_150548.val]
  | cons s M ih =>
    rw [List.map_cons]
    change (faceFactor L s).value x * OMA.S_mo_150548.val (M.map (faceFactor L)) x = _
    rw [ih]
    simp only [faceFactor, List.forall_mem_cons]
    split_ifs <;> simp_all

private theorem zx (K : Finset (Finset V)) (L : Finset (Finset W))
    (M : List (Finset V)) (hL : DownwardClosed L) (hM : ∀ s ∈ M, s ∈ K)
    (hK : ∀ s ∈ K, ∃ t ∈ M, s ⊆ t) (S : Finset V) (x : V → W) :
    OMA.S_mo_150548.val (M.map (faceFactor L)) x = (if Valid K L x then 1 else 0) ∧
    (∀ f ∈ M.map (faceFactor L), IsLocal f) ∧
    total Sᶜ (M.map (faceFactor L)) x = completions K L S x := by
  have H (y : V → W) : (∀ s ∈ M, s.image y ∈ L) ↔ Valid K L y := by
    refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ h s (hM s hs)⟩
    obtain ⟨t,ht,hs⟩ := hK s hs
    exact hL _ (h t ht) _ (image_subset_image hs)
  have E (y : V → W) : OMA.S_mo_150548.val (M.map (faceFactor L)) y = if Valid K L y then 1 else 0 := by
    simp only [zp, H]
  refine ⟨E x, ?_, ?_⟩
  · intro f hf
    obtain ⟨s,_,rfl⟩ := mem_map.mp hf
    exact zn L s
  · unfold total completions
    calc
      _ = ∑ y : V → W, if Valid K L y ∧ agrees S y x then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        rw [compl_compl, E]
        split_ifs <;> simp_all
      _ = _ := by
        simpa using (sum_boole (R := ℕ) (fun y : V → W ↦ Valid K L y ∧ agrees S y x)
          univ)

private theorem zy (K : Finset (Finset V)) (L : Finset (Finset W))
    (S : Finset V) (i : V) (x : V → W) (hi : i ∉ S) :
    (∑ z : W, completions K L (insert i S) (update x i z)) = completions K L S x := by
  unfold completions
  let T := univ.filter (fun y : V → W ↦ Valid K L y ∧ agrees S y x)
  rw [card_eq_sum_card_fiberwise (f := fun y : V → W ↦ y i)
    (s := T) (t := univ) (by simp)]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  ext y
  simp only [T, Finset.mem_filter, mem_univ, true_and, zt hi]
  tauto

private theorem zw (K : Finset (Finset V)) (L : Finset (Finset W)) (N : ℕ)
    (S : ℕ → Finset V) (x : V → W) (h0 : S 0 = ∅) (hN : S N = univ)
    (hp : 0 < completions K L ∅ x) :
    (∏ k ∈ range N, (completions K L (S (k+1)) x : ℚ) /
          completions K L (S k) x) =
        if Valid K L x then 1 / (completions K L ∅ x : ℚ) else 0 := by
  let C (k : ℕ) := (completions K L (S k) x : ℚ)
  have H (T : Finset V) (hx : Valid K L x) : 0 < completions K L T x := by
    apply card_pos.mpr
    exact ⟨x, Finset.mem_filter.mpr ⟨mem_univ _, hx, fun _ _ ↦ rfl⟩⟩
  have hfull : completions K L univ x = (if Valid K L x then 1 else 0) := by
    unfold completions
    simp only [zv]
    split_ifs with h
    · have he : univ.filter (fun y : V → W ↦ Valid K L y ∧ y = x) = {x} := by
        ext y
        by_cases H : y = x <;> simp_all
      rw [he,card_singleton]
    · have he : univ.filter (fun y : V → W ↦ Valid K L y ∧ y = x) = ∅ := by
        ext y
        by_cases H : y = x <;> simp_all
      rw [he,Finset.card_empty]
  change (∏ k ∈ range N, C (k+1) / C k) = _
  split_ifs with hx
  · have Cpos (k : ℕ) : C k ≠ 0 := by
      have hh : (completions K L (S k) x : ℚ) ≠ 0 := by exact_mod_cast (H (S k) hx).ne'
      exact hh
    have hprod (n : ℕ) : (∏ k ∈ range n, C (k+1) / C k) = C n / C 0 := by
      induction n with
      | zero => simp [Cpos]
      | succ n ih =>
        rw [Finset.prod_range_succ, ih]
        field_simp [Cpos n]
    rw [hprod]
    simp [C,hN,h0,hfull,hx]
  · have hz : C N = 0 := by simp [C,hN,hfull,hx]
    have hn0 : C 0 ≠ 0 := by
      change (completions K L (S 0) x : ℚ) ≠ 0
      rw [h0]
      exact_mod_cast hp.ne'
    have hex : ∃ k < N, C (k+1) = 0 := by
      cases N with
      | zero => exact (hn0 hz).elim
      | succ n => exact ⟨n, lt_succ_self n, hz⟩
    obtain ⟨k,hk,hz⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hk) (by simp [hz])

private theorem zu (K : Finset (Finset V)) :
    0 < completions K K ∅ (id : V → V) := by
  apply card_pos.mpr
  exact ⟨id, Finset.mem_filter.mpr ⟨mem_univ _, by simp [Valid], by simp [agrees]⟩⟩

private theorem zr (F : List (Factor V W)) (i : V) :
    i ∈ scopeUnion F ↔ ∃ f ∈ F, i ∈ f.scope := by
  induction F with
  | nil => simp [scopeUnion]
  | cons f F ih =>
    change i ∈ f.scope ∪ scopeUnion F ↔ _
    simp [ih]

private theorem zs (F : List (Factor V W)) (h : ∀ f ∈ F, IsLocal f)
    (x y : V → W) (hxy : agrees (scopeUnion F) x y) : OMA.S_mo_150548.val F x = OMA.S_mo_150548.val F y := by
  unfold OMA.S_mo_150548.val
  congr 1
  apply map_congr_left
  intro f hf
  exact h f hf x y (fun i hi ↦ hxy i ((zr F i).mpr ⟨f,hf,hi⟩))

private theorem split_val (F : List (Factor V W)) (i : V) (x : V → W) :
    OMA.S_mo_150548.val (bucket F i) x * OMA.S_mo_150548.val (outside F i) x = OMA.S_mo_150548.val F x := by
  induction F with
  | nil => simp [bucket,outside,OMA.S_mo_150548.val]
  | cons f F ih =>
    by_cases hf : i ∈ f.scope
    · simp [bucket, outside, OMA.S_mo_150548.val, hf] at ih ⊢
      rw [mul_assoc, ih]
    · simp [bucket, outside, OMA.S_mo_150548.val, hf] at ih ⊢
      rw [mul_left_comm, ih]

private theorem zz (F : List (Factor V W)) (i : V) (h : ∀ f ∈ F, IsLocal f) :
    IsLocal (eliminate F i) ∧ ∀ x,
        OMA.S_mo_150548.val (eliminate F i :: outside F i) x = ∑ z : W, OMA.S_mo_150548.val F (update x i z) := by
  have hB : ∀ f ∈ bucket F i, IsLocal f := by
    intro f hf
    exact h f ((List.mem_filter.mp hf).1)
  have hO : ∀ x z, OMA.S_mo_150548.val (outside F i) (update x i z) = OMA.S_mo_150548.val (outside F i) x := by
    intro x z
    apply zs _ (fun f hf ↦ h f (List.mem_filter.mp hf).1)
    intro j hj
    have H : j ≠ i := by
      rintro rfl
      obtain ⟨f,hf,hfi⟩ := (zr _ _).mp hj
      simpa [outside, hfi] using hf
    exact update_of_ne H _ _
  constructor
  · intro x y hxy
    apply Finset.sum_congr rfl
    intro z _
    apply zs _ hB
    intro j hj
    by_cases H : j = i
    · subst j
      simp
    · simp only [update_of_ne H]
      exact hxy j (mem_erase.mpr ⟨H,hj⟩)
  · intro x
    change (∑ z : W, OMA.S_mo_150548.val (bucket F i) (update x i z)) * OMA.S_mo_150548.val (outside F i) x = _
    rw [sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    rw [← hO x z, split_val]

private theorem zq (F : List (Factor V W)) (S : Finset V) (i : V) (hi : i ∉ S)
    (x : V → W) (h : ∀ f ∈ F, IsLocal f) :
    total S (eliminate F i :: outside F i) x = total (insert i S) F x := by
  unfold total
  simp_rw [← sum_filter, (zz F i h).2]
  rw [sum_comm, ← sum_fiberwise _ (fun y : V → W ↦ y i) (OMA.S_mo_150548.val F)]
  apply Finset.sum_congr rfl
  intro z _
  refine sum_bij' (fun y _ ↦ update y i z)
    (fun y _ ↦ update y i (x i)) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
    intro j hj
    have H : j ≠ i ∧ j ∉ S := by simpa only [mem_insert, not_or] using (mem_compl.mp hj)
    rw [update_of_ne H.1]
    exact (Finset.mem_filter.mp hy).2 j (mem_compl.mpr H.2)
  · intro y hy
    refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro j hj
    by_cases H : j = i
    · subst j
      simp
    · rw [update_of_ne H]
      apply (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2 j
      exact mem_compl.mpr (by simp [H, mem_compl.mp hj])
  · intro y hy
    funext j
    by_cases H : j = i
    · subst j
      simpa using ((Finset.mem_filter.mp hy).2 i (mem_compl.mpr hi)).symm
    · simp [update_of_ne H]
  · intro y hy
    funext j
    by_cases H : j = i
    · subst j
      simpa using (Finset.mem_filter.mp hy).2.symm
    · simp [update_of_ne H]
  · intro y _
    rfl

private theorem eval_all (F : List (Factor V W)) (is : List V) (x : V → W) (hN : is.Nodup)
    (h : ∀ f ∈ F, IsLocal f) : OMA.S_mo_150548.val (eliminateAll is F) x = total is.toFinset F x := by
  induction is generalizing F with
  | nil =>
    simp [eliminateAll, total, zv, eq_comm]
  | cons i is ih =>
    obtain ⟨hi,hN⟩ := nodup_cons.mp hN
    rw [eliminateAll, ih _ hN, toFinset_cons]
    · exact zq F is.toFinset i (by simpa using hi) x h
    · intro f hf
      rcases mem_cons.mp hf with rfl|hf
      · exact (zz F i h).1
      · exact h f (List.mem_filter.mp hf).1

private theorem zo (f : Factor V W) (h : IsLocal f) :
    card (f.scope → W) = card W ^ f.scope.card ∧
      ∀ w x, fromTable f w (fun i ↦ x i) = f.value x := by
  constructor
  · simp [Fintype.card_fun]
  · intro w x
    apply h
    intro i hi
    simp [hi]

theorem OMA.solution : type_of% @OMA.S_mo_150548.main := by
  intro V W _ _ _ _
  exact ⟨zx, zy, zw, zu,
    zz, eval_all, zo⟩
