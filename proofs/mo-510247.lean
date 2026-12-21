import OMAStatements.S_mo_510247

open Nat Finset Set Int Fin Fintype
open OMA.S_mo_510247

lemma contract_snoc_lt {G : Type} [Mul G] (n : ℕ) (g : Fin (n + 1) → G) (r : G) (j : Fin n) :
    contractNth (castSucc (castSucc j)) (· * ·) (snoc g r : Fin (n + 2) → G) =
      snoc (contractNth (castSucc j) (· * ·) g) r := by
  funext k
  refine lastCases ?_ (fun k => ?_) k
  · rw [snoc_last, contractNth_apply_of_gt _ _ _ _ (by simp)]
    rw [succ_last, snoc_last]
  · rw [snoc_castSucc]
    rcases lt_trichotomy (k : ℕ) j with h | h | h
    · rw [contractNth_apply_of_lt _ _ _ _ (by simpa using h),
        contractNth_apply_of_lt _ _ _ _ (by simpa using h)]
      simp [snoc_castSucc]
    · rw [contractNth_apply_of_eq _ _ _ _ (by simpa using h),
        contractNth_apply_of_eq _ _ _ _ (by simpa using h)]
      simp [snoc_castSucc]
      rw [succ_castSucc, snoc_castSucc]
    · rw [contractNth_apply_of_gt _ _ _ _ (by simpa using h),
        contractNth_apply_of_gt _ _ _ _ (by simpa using h)]
      rw [succ_castSucc, snoc_castSucc]

lemma contract_snoc_mid {G : Type} [Mul G] (n : ℕ) (g : Fin (n + 1) → G) (r : G) :
    contractNth (castSucc (last n)) (· * ·) (snoc g r : Fin (n + 2) → G) =
      snoc (fun i : Fin n => g (castSucc i)) (g (last n) * r) := by
  funext k
  refine lastCases ?_ (fun k => ?_) k
  · rw [snoc_last, contractNth_apply_of_eq _ _ _ _ (by simp)]
    simp [snoc_castSucc, succ_last]
  · rw [snoc_castSucc, contractNth_apply_of_lt _ _ _ _ (by simp)]
    simp [snoc_castSucc]

lemma contract_snoc_last {G : Type} [Mul G] (n : ℕ) (g : Fin (n + 1) → G) (r : G) :
    contractNth (last (n + 1)) (· * ·) (snoc g r : Fin (n + 2) → G) = g := by
  funext k
  rw [contractNth_apply_of_lt _ _ _ _ (by rw [val_last]; exact k.isLt)]
  simp [snoc_castSucc]


lemma snoc_zero' {G : Type} (n : ℕ) (g : Fin (n + 1) → G) (r : G) :
    (snoc g r : Fin (n + 2) → G) 0 = g 0 := by
  have : (0 : Fin (n + 2)) = castSucc (0 : Fin (n + 1)) := rfl
  rw [this, snoc_castSucc]

lemma snoc_tail' {G : Type} (n : ℕ) (g : Fin (n + 1) → G) (r : G) :
    (fun i : Fin (n + 1) => (snoc g r : Fin (n + 2) → G) i.succ) =
      snoc (fun i : Fin n => g i.succ) r := by
  funext i
  refine lastCases ?_ (fun k => ?_) i
  · simp [snoc_last]
  · have : (castSucc k).succ = castSucc k.succ := rfl
    rw [this, snoc_castSucc, snoc_castSucc]

lemma cocycle_pt {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M] (n : ℕ)
    (f : (Fin (n + 1) → G) → M) (hf : dcoch (n + 1) f = 0) (g : Fin (n + 1) → G) (r : G) :
    g 0 • f (snoc (fun k : Fin n => g k.succ) r) +
      ∑ j : Fin n, ((-1 : ℤ) ^ ((j : ℕ) + 1)) •
        f (snoc (contractNth (castSucc j) (· * ·) g) r) +
      ((-1 : ℤ) ^ (n + 1)) • f (snoc (fun k : Fin n => g (castSucc k)) (g (last n) * r)) +
      ((-1 : ℤ) ^ (n + 2)) • f g = 0 := by
  have h := congrFun hf (snoc g r)
  simp only [dcoch, Pi.zero_apply] at h
  rw [snoc_zero', snoc_tail', sum_univ_castSucc, sum_univ_castSucc] at h
  simp only [contract_snoc_lt, contract_snoc_mid, contract_snoc_last, val_castSucc,
    val_last] at h
  rw [← h]
  abel


lemma cocycle_sum {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M] (n : ℕ)
    (f : (Fin (n + 1) → G) → M) (hf : dcoch (n + 1) f = 0) {ι : Type} [Fintype ι]
    (s : ι → G) (g : Fin (n + 1) → G) :
    g 0 • ∑ i, f (snoc (fun k : Fin n => g k.succ) (s i)) +
      ∑ j : Fin n, ((-1 : ℤ) ^ ((j : ℕ) + 1)) •
        ∑ i, f (snoc (contractNth (castSucc j) (· * ·) g) (s i)) +
      ((-1 : ℤ) ^ (n + 1)) •
        ∑ i, f (snoc (fun k : Fin n => g (castSucc k)) (g (last n) * s i)) +
      ((-1 : ℤ) ^ (n + 2)) • ((card ι) • f g) = 0 := by
  have h := sum_congr (s₁ := (Finset.univ : Finset ι)) rfl
    (fun i _ => cocycle_pt n f hf g (s i))
  simp only [sum_add_distrib, sum_const_zero, ← smul_sum,
    Finset.sum_const, Finset.card_univ] at h
  rw [sum_comm] at h
  simp only [← smul_sum] at h
  exact h


lemma contract_last {G : Type} [Mul G] (n : ℕ) (g : Fin (n + 1) → G) :
    contractNth (last n) (· * ·) g = fun k : Fin n => g (castSucc k) := by
  funext k
  rw [contractNth_apply_of_lt _ _ _ _ (by rw [val_last]; exact k.isLt)]

lemma zsmul_rat {M : Type} [AddCommGroup M] [Module ℚ M] (z : ℤ) (m : M) :
    z • m = (z : ℚ) • m := (cast_smul_eq_zsmul ℚ z m).symm

lemma core {G M : Type} [Group G] [AddCommGroup M] [Module ℚ M] [DistribMulAction G M] (n : ℕ)
    (f : (Fin (n + 1) → G) → M) (hf : dcoch (n + 1) f = 0) {ι : Type} [Fintype ι] [Nonempty ι]
    (s : ι → G)
    (hs : ∀ g : G, ∃ σ : ι ≃ ι, ∀ (x : Fin n → G) (i : ι),
      f (snoc x (g * s i)) = f (snoc x (s (σ i)))) :
    dcoch n (fun x : Fin n → G =>
      (((-1 : ℚ) ^ (n + 1) / (card ι : ℚ)) • ∑ i, f (snoc x (s i)))) = f := by
  funext g
  have hE := cocycle_sum n f hf s g
  obtain ⟨σ, hσ⟩ := hs (g (last n))
  have h3 : ∑ i, f (snoc (fun k : Fin n => g (castSucc k)) (g (last n) * s i)) =
      ∑ i, f (snoc (fun k : Fin n => g (castSucc k)) (s i)) := by
    simp only [hσ]
    exact Equiv.sum_comp σ (fun i => f (snoc (fun k : Fin n => g (castSucc k)) (s i)))
  rw [h3] at hE
  simp only [dcoch]
  rw [sum_univ_castSucc, contract_last]
  set c : ℚ := (-1 : ℚ) ^ (n + 1) / (card ι : ℚ) with hc
  have hN : (card ι : ℚ) ≠ 0 := by
    have : 0 < card ι := card_pos
    exact_mod_cast this.ne'
  have e1 : g 0 • (c • ∑ i, f (snoc (fun i : Fin n => g i.succ) (s i))) =
      c • (g 0 • ∑ i, f (snoc (fun i : Fin n => g i.succ) (s i))) :=
    map_rat_smul (DistribSMul.toAddMonoidHom M (g 0)) c _
  have e2 : ∀ (z : ℤ) (m : M), z • (c • m) = c • (z • m) := fun z m => smul_comm z c m
  simp only [e1, e2, val_castSucc, val_last]
  rw [← smul_sum, ← smul_add, ← smul_add]
  have hE' := eq_neg_of_add_eq_zero_left hE
  rw [← add_assoc, hE', zsmul_rat, ← cast_smul_eq_nsmul ℚ, smul_smul, smul_neg, smul_smul]
  have hp : ((-1 : ℚ) ^ (n + 1)) * ((-1) ^ (n + 2)) = -1 := by
    rw [← pow_add, show n + 1 + (n + 2) = 2 * (n + 1) + 1 by ring, pow_succ, pow_mul]
    simp
  have : c * (((-1 : ℤ) ^ (n + 2) : ℤ) * (card ι : ℚ)) = -1 := by
    rw [hc]
    push_cast
    field_simp
    exact hp
  rw [this]
  simp


lemma loc_snoc {G M : Type} [TopologicalSpace G] (n : ℕ) (f : (Fin (n + 1) → G) → M)
    (hf : IsLocallyConstant f) (c : G) :
    IsLocallyConstant (fun x : Fin n → G => f (snoc x c)) := by
  have hc : Continuous (fun x : Fin n → G => (snoc x c : Fin (n + 1) → G)) := by
    exact Continuous.finSnoc continuous_id continuous_const
  exact hf.comp_continuous hc

lemma uniform_open {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ) (f : (Fin (n + 1) → G) → M)
    (hf : IsLocallyConstant f) :
    ∃ U : OpenNormalSubgroup G, ∀ (x : Fin n → G) (g u : G), u ∈ U →
      f (snoc x (g * u)) = f (snoc x g) := by
  let a : ((Fin n → G) × G) × G → M := fun p => f (snoc p.1.1 (p.1.2 * p.2))
  let b : ((Fin n → G) × G) × G → M := fun p => f (snoc p.1.1 p.1.2)
  have ha : IsLocallyConstant a := by
    have hc : Continuous (fun p : ((Fin n → G) × G) × G =>
        (snoc p.1.1 (p.1.2 * p.2) : Fin (n + 1) → G)) := by
      apply Continuous.finSnoc
      · fun_prop
      · fun_prop
    exact hf.comp_continuous hc
  have hb : IsLocallyConstant b := by
    have hc : Continuous (fun p : ((Fin n → G) × G) × G =>
        (snoc p.1.1 p.1.2 : Fin (n + 1) → G)) := by
      apply Continuous.finSnoc
      · fun_prop
      · fun_prop
    exact hf.comp_continuous hc
  have hO : IsOpen {p : ((Fin n → G) × G) × G | a p = b p} := by
    have : {p : ((Fin n → G) × G) × G | a p = b p} =
        ⋃ m : M, (a ⁻¹' {m} ∩ b ⁻¹' {m}) := by
      ext p
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, Set.mem_preimage,
        mem_singleton_iff]
      constructor
      · intro h
        exact ⟨a p, rfl, h.symm⟩
      · rintro ⟨m, h1, h2⟩
        rw [h1, h2]
    rw [this]
    exact isOpen_iUnion fun m => (ha.isOpen_fiber m).inter (hb.isOpen_fiber m)
  obtain ⟨u, v, hu, hv, hsu, htv, huv⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (Set.univ : Set ((Fin n → G) × G)))
    (isCompact_singleton : IsCompact ({1} : Set G)) hO (by
      rintro ⟨p, q⟩ ⟨-, hq⟩
      have hq' : q = 1 := hq
      subst hq'
      simp [a, b])
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hv
    (htv rfl)
  refine ⟨U, fun x g w hw => ?_⟩
  have := huv (mk_mem_prod (hsu (mem_univ (x, g))) (hU hw))
  exact this


lemma loc_sum {G M : Type} [TopologicalSpace G] {ι : Type} [Fintype ι] [AddCommGroup M]
    [Module ℚ M] {n : ℕ} (F : ι → (Fin n → G) → M) (hF : ∀ i, IsLocallyConstant (F i)) (c : ℚ) :
    IsLocallyConstant (fun x => c • ∑ i, F i x) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  choose U hU hxU hUe using fun i => (IsLocallyConstant.iff_exists_open _).mp (hF i) x
  refine ⟨⋂ i, U i, isOpen_iInter_of_finite hU, mem_iInter.mpr hxU, fun y hy => ?_⟩
  have : ∀ i, F i y = F i x := fun i => hUe i y (mem_iInter.mp hy i)
  simp only [this]

theorem OMA.solution : type_of% @OMA.S_mo_510247.main := by
  intro G _ _ _ _ _ M _ _ _ _ n f hf hcoc
  obtain ⟨U, hU⟩ := uniform_open n f hf
  have : Finite (G ⧸ U.toSubgroup) := inferInstance
  have : Fintype (G ⧸ U.toSubgroup) := ofFinite _
  have : Nonempty (G ⧸ U.toSubgroup) := ⟨1⟩
  have hs : ∀ g : G, ∃ σ : (G ⧸ U.toSubgroup) ≃ (G ⧸ U.toSubgroup),
      ∀ (x : Fin n → G) (i : G ⧸ U.toSubgroup),
        f (snoc x (g * (Quotient.out i : G))) = f (snoc x (Quotient.out (σ i) : G)) := by
    intro g
    refine ⟨MulAction.toPerm g, fun x i => ?_⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup (g * (Quotient.out i : G))
    have h1 : (MulAction.toPerm g) i = (QuotientGroup.mk (g * (Quotient.out i : G)) :
        G ⧸ U.toSubgroup) := by
      conv_lhs => rw [← Quotient.out_eq i]
      rfl
    rw [h1, hu]
    exact (hU x _ _ u.2).symm
  refine ⟨_, ?_, core n f hcoc (fun i : G ⧸ U.toSubgroup => (Quotient.out i : G)) hs⟩
  exact loc_sum (fun i x => f (snoc x (Quotient.out i : G)))
    (fun i => loc_snoc n f hf _) _
