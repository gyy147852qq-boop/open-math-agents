import OMAStatements.S_mo_185777

open Nat Finset Function Set Real ENNReal Fintype
open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_185777.main := by
  intro C hC c hc
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * C - 1) / c)
  let n : ℕ := max 1 k
  have hn1 : 1 ≤ n := le_max_left 1 k
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hkn : (k : ℝ) ≤ (n : ℝ) := cast_le.mpr (le_max_right 1 k)
  have h_exp : C * exp (-c * (n : ℝ)) < 1 / 2 := by
    have h1 : 2 * C < 1 + c * (n : ℝ) := by
      have hdiv : (2 * C - 1) / c < (n : ℝ) := lt_of_lt_of_le hk hkn
      have hmul : 2 * C - 1 < c * (n : ℝ) := (div_lt_iff₀ hc).mp hdiv |>.trans_eq (mul_comm _ _)
      linarith
    have h2 : 2 * C < exp (c * (n : ℝ)) := lt_of_lt_of_le h1 (by linarith [add_one_le_exp (c * (n : ℝ))])
    have h3 : exp (-c * (n : ℝ)) = (exp (c * (n : ℝ)))⁻¹ := by
      rw [← exp_neg]; congr 1; ring
    rw [h3]
    have hexp_pos : 0 < exp (c * (n : ℝ)) := exp_pos _
    calc C * (exp (c * (n : ℝ)))⁻¹
        < C * (2 * C)⁻¹ := mul_lt_mul_of_pos_left (inv_strictAnti₀ (by positivity) h2) hC
      _ = 1 / 2 := by field_simp
  let M : ℕ := 2 * n ^ 2
  have hM_pos : 0 < M := by positivity
  let V := PiLp 1 (fun _ : Fin M => ℝ)
  let S := Fin M × Bool
  let f : S → V := fun s => (if s.2 then (1 : ℝ) else -1) • PiLp.single 1 s.1 (1 : ℝ)
  have hf_norm : ∀ s : S, ‖f s‖ ≤ 1 := by
    intro s
    dsimp [f]
    rw [norm_smul, PiLp.norm_single]
    cases s.2 <;> norm_num
  have hf_sum : (∑ s : S, f s) = 0 := by
    dsimp [S, f]
    rw [sum_prod_type]
    refine sum_eq_zero fun j _ => ?_
    simp only [sum_bool, ↓reduceIte, Bool.false_eq_true]
    module
  refine ⟨n, hn1, V, inferInstance, inferInstance, inferInstance, S, inferInstance,
    ⟨⟨⟨0, hM_pos⟩, true⟩⟩, f, hf_norm, hf_sum, ?_, ?_, ?_⟩
  · intro i ω
    exact hf_norm (ω i)
  · intro i
    have heq : (∑ ω : Fin n → S, f (ω i)) =
        ∑ p : S × ((j : {j : Fin n // j ≠ i}) → S), f p.1 :=
      sum_equiv (Equiv.piSplitAt i (fun _ : Fin n => S)) _ _ (fun _ => rfl)
    rw [heq, sum_prod_type]
    simp only [sum_const, Finset.card_univ]
    rw [← smul_sum, hf_sum, smul_zero]
  · let Ω := Fin n → S
    let g : Ω → V := fun ω => ∑ i : Fin n, f (ω i)
    have hofLp_sum : ∀ (ω : Ω) (m : Fin M), (g ω).ofLp m = ∑ i : Fin n, (f (ω i)).ofLp m := by
      intro ω m
      dsimp [g]
      have h : ∀ (T : Finset (Fin n)),
          (∑ i ∈ T, f (ω i)).ofLp m = ∑ i ∈ T, (f (ω i)).ofLp m := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [sum_insert ha, PiLp.add_apply, ih, sum_insert ha]
      exact h Finset.univ
    have hgood_bound : ∀ ω : Ω, Injective (fun i => (ω i).1) →
        (1 : ℝ) ≤ ‖((n : ℝ)⁻¹) • g ω‖ := by
      intro ω hinj
      have hnorm_g : (n : ℝ) ≤ ‖g ω‖ := by
        rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal) (g ω)]
        simp only [toReal_one, Real.rpow_one, div_one]
        have hsub : ∑ m ∈ Finset.univ.image (fun i : Fin n => (ω i).1), ‖(g ω).ofLp m‖ ≤
            ∑ m : Fin M, ‖(g ω).ofLp m‖ :=
          sum_le_univ_sum_of_nonneg (fun _ => norm_nonneg _)
        have himg : ∑ m ∈ Finset.univ.image (fun i : Fin n => (ω i).1), ‖(g ω).ofLp m‖ = (n : ℝ) := by
          rw [sum_image (fun a _ b _ hab => hinj hab)]
          have hcoord : ∀ i₀ : Fin n, ‖(g ω).ofLp (ω i₀).1‖ = 1 := by
            intro i₀
            rw [hofLp_sum]
            have hsingle : ∑ i : Fin n, (f (ω i)).ofLp (ω i₀).1 = (f (ω i₀)).ofLp (ω i₀).1 := by
              refine sum_eq_single i₀ (fun i _ hi => ?_) (fun h => (h (Finset.mem_univ _)).elim)
              dsimp [f]
              rw [PiLp.smul_apply, PiLp.single_apply]
              have hne : (ω i₀).1 ≠ (ω i).1 := fun h => hi (hinj h.symm)
              simp [hne]
            rw [hsingle]
            dsimp [f]
            rw [PiLp.smul_apply, PiLp.single_apply, if_pos rfl]
            cases (ω i₀).2 <;> norm_num
          simp [hcoord]
        linarith
      rw [norm_smul, norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      calc (1 : ℝ) = (n : ℝ)⁻¹ * (n : ℝ) := (inv_mul_cancel₀ hn_pos.ne').symm
        _ ≤ (n : ℝ)⁻¹ * ‖g ω‖ := mul_le_mul_of_nonneg_left hnorm_g (inv_nonneg.mpr hn_pos.le)
    let bad := Finset.univ.filter fun ω : Ω => ¬ Injective (fun i => (ω i).1)
    let good := Finset.univ.filter fun ω : Ω => Injective (fun i => (ω i).1)
    let pairs := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2
    let coll : Fin n × Fin n → Finset Ω := fun p =>
      Finset.univ.filter fun ω : Ω => (ω p.1).1 = (ω p.2).1
    have hbad_sub : bad ⊆ pairs.biUnion coll := by
      intro ω hω
      simp only [bad, mem_filter, Finset.mem_univ, true_and, Injective, not_forall] at hω
      obtain ⟨i, j, hij, hne⟩ := hω
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
      · exact mem_biUnion.mpr ⟨(j, i), mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
          mem_filter.mpr ⟨Finset.mem_univ _, hij.symm⟩⟩
    have hpairs : 2 * pairs.card ≤ n ^ 2 := by
      let pairs' := pairs.map ⟨Prod.swap, Prod.swap_injective⟩
      have hdisj : Disjoint pairs pairs' := by
        rw [Finset.disjoint_left]
        intro p hp hp'
        simp only [pairs, mem_filter, Finset.mem_univ, true_and] at hp
        simp only [pairs', mem_map, Embedding.coeFn_mk, pairs, mem_filter,
          Finset.mem_univ, true_and] at hp'
        obtain ⟨q, hq, hq_eq⟩ := hp'
        rw [← hq_eq] at hp
        change q.2 < q.1 at hp
        exact lt_asymm hq hp
      have hunion : (pairs ∪ pairs').card ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
        card_le_univ _
      rw [card_union_of_disjoint hdisj, card_map, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin] at hunion
      linarith [sq n]
    have hcoll_card : ∀ p ∈ pairs, M * (coll p).card ≤ card Ω := by
      intro p hp
      simp only [pairs, mem_filter, Finset.mem_univ, true_and] at hp
      let phi : Ω → Bool × ({k : Fin n // k ≠ p.2} → S) := fun ω => ((ω p.2).2, fun k => ω k.1)
      have hinj_on : InjOn phi (coll p) := by
        intro ω₁ h₁ ω₂ h₂ hphi
        simp only [mem_coe, coll, mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        have hb : (ω₁ p.2).2 = (ω₂ p.2).2 := congrArg Prod.fst hphi
        have hrest : ∀ k : {k : Fin n // k ≠ p.2}, ω₁ k.1 = ω₂ k.1 :=
          fun k => congrFun (congrArg Prod.snd hphi) k
        funext i
        by_cases hi : i = p.2
        · subst hi
          exact Prod.ext (h₁.symm.trans ((congrArg Prod.fst (hrest ⟨p.1, hp.ne⟩)).trans h₂)) hb
        · exact hrest ⟨i, hi⟩
      have hcard_le : (coll p).card ≤ card (Bool × ({k : Fin n // k ≠ p.2} → S)) :=
        card_le_card_of_injOn phi (fun _ _ => Finset.mem_univ _) hinj_on
      have hsub_card : card {k : Fin n // k ≠ p.2} = n - 1 := by
        rw [card_subtype_compl, Fintype.card_fin]
        simp
      have hS_card : card S = M * 2 := by
        dsimp [S]
        rw [Fintype.card_prod, Fintype.card_fin, card_bool]
      have hΩ_card : card Ω = (card S) ^ n := by
        dsimp [Ω]
        rw [Fintype.card_fun, Fintype.card_fin]
      rw [Fintype.card_prod, card_bool, Fintype.card_fun, hsub_card] at hcard_le
      calc M * (coll p).card
          ≤ M * (2 * (card S) ^ (n - 1)) := mul_le_mul_left M hcard_le
        _ = (M * 2) * (card S) ^ (n - 1) := by ring
        _ = card S * (card S) ^ (n - 1) := by rw [hS_card]
        _ = (card S) ^ ((n - 1) + 1) := by rw [pow_succ']
        _ = (Fintype.card S) ^ n := by rw [Nat.sub_add_cancel hn1]
        _ = card Ω := hΩ_card.symm
    have hbad_bound : 4 * bad.card ≤ card Ω := by
      have h1 : M * bad.card ≤ M * (pairs.biUnion coll).card :=
        mul_le_mul_left M (card_le_card hbad_sub)
      have h2 : M * (pairs.biUnion coll).card ≤ M * ∑ p ∈ pairs, (coll p).card :=
        mul_le_mul_left M card_biUnion_le
      have h3 : M * ∑ p ∈ pairs, (coll p).card = ∑ p ∈ pairs, M * (coll p).card := by
        rw [mul_sum]
      have h4 : ∑ p ∈ pairs, M * (coll p).card ≤ ∑ _p ∈ pairs, card Ω :=
        sum_le_sum hcoll_card
      have h5 : ∑ _p ∈ pairs, card Ω = pairs.card * card Ω := by
        rw [sum_const, smul_eq_mul]
      have hM_bad : 2 * M * bad.card ≤ (2 * pairs.card) * card Ω := by
        have hle : M * bad.card ≤ pairs.card * card Ω :=
          h1.trans (h2.trans (h3 ▸ h4.trans_eq h5))
        nlinarith
      have hM_bad' : 2 * M * bad.card ≤ n ^ 2 * card Ω :=
        hM_bad.trans (mul_le_mul_right (card Ω) hpairs)
      have h4n : n ^ 2 * (4 * bad.card) ≤ n ^ 2 * card Ω := by
        have : n ^ 2 * (4 * bad.card) = 2 * M * bad.card := by dsimp [M]; ring
        linarith
      exact le_of_mul_le_mul_left h4n (by positivity)
    have hpart : good.card + bad.card = card Ω := by
      have hdisj : Disjoint good bad := by
        rw [Finset.disjoint_left]
        intro ω hg hb
        simp only [good, bad, mem_filter, Finset.mem_univ, true_and] at hg hb
        exact hb hg
      have hunion : good ∪ bad = Finset.univ := by
        ext ω
        simp only [good, bad, Finset.mem_union, mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact Classical.em _
      rw [← card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hgood_sub : good ⊆ Finset.univ.filter fun ω : Ω =>
        (1 : ℝ) ≤ ‖((n : ℝ)⁻¹) • ∑ i : Fin n, f (ω i)‖ := by
      intro ω hω
      simp only [good, mem_filter, Finset.mem_univ, true_and] at hω ⊢
      exact hgood_bound ω hω
    have hfilt_card : 3 * card Ω ≤ 4 * (Finset.univ.filter fun ω : Ω =>
        (1 : ℝ) ≤ ‖((n : ℝ)⁻¹) • ∑ i : Fin n, f (ω i)‖).card := by
      have hle : good.card ≤ (Finset.univ.filter fun ω : Ω =>
          (1 : ℝ) ≤ ‖((n : ℝ)⁻¹) • ∑ i : Fin n, f (ω i)‖).card := card_le_card hgood_sub
      omega
    have hΩ_pos : (0 : ℝ) < (card Ω : ℝ) := by
      have : Nonempty S := ⟨⟨⟨0, hM_pos⟩, true⟩⟩
      exact cast_pos.mpr card_pos
    have hge : (3 / 4 : ℝ) ≤
        ((Finset.univ.filter fun ω : Ω =>
          (1 : ℝ) ≤ ‖((n : ℝ)⁻¹) • ∑ i : Fin n, f (ω i)‖).card : ℝ) /
          (card Ω : ℝ) := by
      have hcast : (3 : ℝ) * (card Ω : ℝ) ≤
          4 * ((Finset.univ.filter fun ω : Ω =>
            (1 : ℝ) ≤ ‖((n : ℝ)⁻¹) • ∑ i : Fin n, f (ω i)‖).card : ℝ) := by
        exact_mod_cast hfilt_card
      rw [le_div_iff₀ hΩ_pos]
      linarith
    linarith
