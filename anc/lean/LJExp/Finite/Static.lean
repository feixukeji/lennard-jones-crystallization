import LJExp.Finite.Propagation

/-!
# Uniform deterministic estimates at arbitrary hexagon tolerance

The block and periodisation arguments here adapt `Low.k2_per` and
`Low.k2_frozen_opt`, which use a fixed `1/50` test. We need the smaller
tolerance selected by propagation, with the same constant at every size.
-/

open MeasureTheory Set Filter Topology

namespace LJ.Exp.Finite

open Gen (spacing pY pv)
open Low (Site SPair HexS)

variable {m n τ a : ℝ}

/-- Passage from the unlabelled hexagon predicate to the labelled one. -/
lemma labelled_hex (ha : 0 < a) {κ : Type} {x : κ → Plane} (hx : Function.Injective x)
    {i : κ} (hh : HexS a τ (range x) (x i)) : Local.Hexagonal τ (Gen.resc a x) i := by
  have h := hh.scale (div_pos aLJ_pos ha)
  rw [div_mul_cancel₀ _ ha.ne', ← range_comp] at h
  change HexS aLJ τ (range (Gen.resc a x)) (Gen.resc a x i) at h
  obtain ⟨ν, hν, hcov, hlen, hside, hccw⟩ := h
  choose f hf using (fun k => (hν k).1)
  have hy := Gen.resc_injective ha hx
  refine ⟨f, fun k e => (hν k).2 (by rw [← hf, e]), fun j hj hd => ?_,
    fun k => by rw [hf]; exact hlen k, fun k => by rw [hf, hf]; exact hside k,
    fun k => by rw [hf, hf]; exact hccw k⟩
  obtain ⟨k, hk⟩ := hcov _ (mem_range_self j) (hy.ne hj) hd
  exact ⟨k, hy ((hf k).trans hk)⟩

lemma hex_translate (C : PeriodicConfig) (i : Fin C.n) (s : Site)
    (hh : HexS a τ (range (pY C)) (pY C (i, s))) :
    HexS a τ (range (pY C)) (C.pts i) := by
  have h := hh.translate (pv C (-s))
  have e : (· + pv C (-s)) '' range (pY C) = range (pY C) := by
    ext z
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨(q.1, q.2 + -s), by dsimp only; unfold pY; rw [Gen.pv_add]; abel⟩
    · rintro ⟨q, rfl⟩
      refine ⟨pY C (q.1, q.2 + s), ⟨_, rfl⟩, ?_⟩
      dsimp only; unfold pY; dsimp only
      rw [add_assoc, ← Gen.pv_add, add_neg_cancel_right]
  have e' : pY C (i, s) + pv C (-s) = C.pts i := by
    unfold pY; dsimp only
    rw [add_assoc, ← Gen.pv_add, add_neg_cancel, Gen.pv_zero, add_zero]
  rwa [e, e'] at h

private lemma block_count (C : PeriodicConfig) (ha : 0 < a) (τ : ℝ) (T : Finset (Fin C.n))
    (hT : ∀ i ∈ T, ¬ HexS a τ (range (pY C)) (C.pts i)) :
    ∃ k : ℕ, ∀ M : ℕ, 2 * k ≤ M → ∃ U : Finset (Fin (Gen.blk C M).card),
      (U.card : ℝ) = T.card * ((M : ℝ) - 2 * k) ^ 2 ∧
      ∀ i ∈ U, ¬ Local.Hexagonal τ (Gen.resc a (Gen.blkConf C M)) i := by
  classical
  have hf : (⋃ i : Fin C.n, ⋃ j : Fin C.n,
      {d | ‖C.pts j - C.pts i + pv C d‖ ≤ 13 / 10 * a}).Finite :=
    Set.finite_iUnion fun i => Set.finite_iUnion fun j => Gen.finite_pv C _ _
  let k := hf.toFinset.sup Gen.supN
  refine ⟨k, fun M hM => ?_⟩
  let D : Finset Site := Finset.Ico (k : ℤ) (M - k) ×ˢ Finset.Ico (k : ℤ) (M - k)
  have hDc : D.card = (M - 2 * k) ^ 2 := by
    have : ((M : ℤ) - k - k).toNat = M - 2 * k := by omega
    simp [D, this, pow_two]
  have hsub : ∀ i, ∀ s ∈ D, (i, s) ∈ Gen.blk C M := by
    intro i s hs
    simp only [D, Finset.mem_product, Finset.mem_Ico] at hs
    simp only [Gen.blk, block, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Ico]
    omega
  let f := fun q : ↥(T ×ˢ D) => (Gen.blk C M).equivFin
    ⟨q.1, hsub q.1.1 q.1.2 (Finset.mem_product.mp q.2).2⟩
  have hi : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun q : Gen.blk C M => q.1) ((Gen.blk C M).equivFin.injective h))
  refine ⟨(T ×ˢ D).attach.image f, ?_, fun l hl => ?_⟩
  · rw [Finset.card_image_of_injective _ hi, Finset.card_attach, Finset.card_product, hDc]
    push_cast [Nat.cast_sub hM]; ring
  obtain ⟨⟨⟨i, s⟩, hq⟩, -, rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨hi', hs⟩ := Finset.mem_product.mp hq
  intro hh
  have hh' := Low.hexS_of_hexagonal ha (Gen.blkConf_injective C M) hh
  have e : Gen.blkConf C M (f ⟨(i, s), hq⟩) = pY C (i, s) := by
    unfold Gen.blkConf f; rw [Equiv.symm_apply_apply]
  rw [e] at hh'
  refine hT i hi' (hex_translate C i s (hh'.of_subset ?_ ?_))
  · rintro _ ⟨l, rfl⟩; exact ⟨_, rfl⟩
  rintro _ ⟨q, rfl⟩ hd
  have hsup : Gen.supN (q.2 - s) ≤ k := by
    refine Finset.le_sup (f := Gen.supN) ?_
    rw [hf.mem_toFinset]
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨q.1, by
      rw [mem_ofPred_eq, ← Gen.pY_sub]; exact hd⟩⟩
  have hq' : q ∈ Gen.blk C M := by
    simp only [D, Finset.mem_product, Finset.mem_Ico] at hs
    simp only [Gen.supN, Prod.fst_sub, Prod.snd_sub, max_le_iff] at hsup
    simp only [Gen.blk, block, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Ico]
    omega
  exact ⟨(Gen.blk C M).equivFin ⟨q, hq'⟩, by unfold Gen.blkConf; rw [Equiv.symm_apply_apply]⟩

theorem static_periodic (hn : 2 < n) (hm : n < m) (ht : 0 < τ) (ht' : τ ≤ 1 / 50) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C : PeriodicConfig) (T : Finset (Fin C.n)),
      (∀ i ∈ T, ¬ HexS (spacing m n) τ (range (pY C)) (C.pts i)) →
      (T.card : ℝ) ≤ K * (C.n * (Gen.perEnergy m n C - Gen.e m n)) := by
  classical
  obtain ⟨A, hA, h⟩ := Local.card_nonhex_gen (Gen.pair hn hm)
  have ha := Gen.spacing_pos hn hm
  let K := A * (τ ^ 2)⁻¹
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, fun C T hT => ?_⟩
  obtain ⟨k, hk⟩ := block_count C ha τ T hT
  let D := C.n * (Gen.perEnergy m n C - Gen.e m n)
  have h1 := (((tendsto_one_div_atTop_nhds_zero_nat.const_mul
    (2 * (k : ℝ))).const_sub 1).pow 2).const_mul (T.card : ℝ)
  have h2 := (((Gen.bdT_tendsto C hn hm).div_const 2).const_add D).const_mul K
  have h3 := le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [eventually_ge_atTop (2 * k + 1)] with M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    obtain ⟨U, hu, hu'⟩ := hk M (by omega)
    let x := Gen.blkConf C M
    have hx := Gen.blkConf_injective C M
    have h4 := h τ ht ht' _ (Gen.resc (spacing m n) x) (Gen.resc_injective ha hx)
    rw [Gen.sq_resc ha, ← Gen.excess_eq hn hm hx] at h4
    have h5 : (U.card : ℝ) ≤ K * Gen.excess m n x := by
      refine le_trans ?_ h4
      exact Nat.cast_le.mpr (Finset.card_le_card fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu' i hi⟩)
    rw [hu] at h5
    have h6 := h5.trans (mul_le_mul_of_nonneg_left (Gen.blk_excess_le C hn hm M) hK.le)
    rw [show T.card * (1 - 2 * (k : ℝ) * (1 / M)) ^ 2 =
        T.card * ((M : ℝ) - 2 * k) ^ 2 / (M : ℝ) ^ 2 by field_simp,
      div_le_iff₀ (by positivity)]
    exact h6.trans (le_of_eq (by unfold D; field_simp)))
  simpa [D] using h3

open Low (HB sites)

noncomputable def frozenCost (m n ℓ : ℝ) (S : Finset Site) (x : Fin S.card → Plane) : ℝ :=
  HB m n ℓ S x - HB m n ℓ S (sites ℓ S)

theorem static_frozen_opt (hn : 2 < n) (hm : n < m) (ht : 0 < τ) (ht' : τ ≤ 1 / 50) :
    ∃ K : ℝ, 0 < K ∧ ∀ (S : Finset Site) (x : Fin S.card → Plane),
      Function.Injective (Local.withFrozen (spacing m n) S x) →
      ∀ T : Finset Plane, (∀ p ∈ T, p ∈ SPair.frY (spacing m n) S x ∧
        ¬ HexS (spacing m n) τ (SPair.frY (spacing m n) S x) p) →
      (T.card : ℝ) ≤ K * frozenCost m n (spacing m n) S x := by
  classical
  obtain ⟨K, hK, hper⟩ := static_periodic hn hm ht ht'
  have ha := Gen.spacing_pos hn hm
  obtain ⟨P, -⟩ := Low.exists_good hn hm ha le_rfl
  have he : 2 * Gen.e m n = Low.siteSum m n (spacing m n) := by unfold Gen.e Low.siteSum; ring
  refine ⟨K, hK, ?_⟩
  generalize spacing m n = a at *
  intro S x hx T hT
  obtain ⟨r, hr, hrx, hrs, hrt⟩ : ∃ r : ℝ, 0 ≤ r ∧ (∀ i, ‖x i‖ ≤ r) ∧
      (∀ s ∈ S, ‖triPoint a s‖ ≤ r) ∧ (∀ p ∈ T, ‖p‖ ≤ r) := by
    let U := (Finset.univ.image x ∪ S.image (triPoint a)) ∪ T
    have hm : ∀ p ∈ U, ‖p‖ ≤ ∑ q ∈ U, ‖q‖ :=
      fun p hp => Finset.single_le_sum (f := fun q => ‖q‖) (fun q _ => norm_nonneg _) hp
    exact ⟨_, Finset.sum_nonneg fun p _ => norm_nonneg p, fun i => hm _ (by simp [U]),
      fun i hi => hm _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))),
      fun p hp => hm _ (by simp [U, hp])⟩
  let w := SPair.sgn S (Fin S.card)
  let z := SPair.spt a S x
  let err := fun R => ∑ i, ∑ j, w i * w j *
    (Low.Uper m n a R (z i - z j) - Gen.V m n ‖z i - z j‖)
  have hlim : Tendsto err atTop (𝓝 0) := by
    have h : Tendsto err atTop (𝓝 (∑ i, ∑ j, w i * w j *
        (Gen.V m n ‖z i - z j‖ - Gen.V m n ‖z i - z j‖))) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        ((Low.tendsto_Uper hn hm ha _).sub_const _).const_mul _
    simpa using h
  have hL := ((hlim.div_const 2).const_add (frozenCost m n a S x)).const_mul K
  rw [zero_div, add_zero] at hL
  refine ge_of_tendsto hL ?_
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt ((2 * r + 4 * a) / a)
  filter_upwards [eventually_ge_atTop (max 1 R₀)] with R hR'
  have hR : 0 < R := (le_max_left _ _).trans hR'
  have hRa : 2 * r + 4 * a < a * R := by
    have : (R₀ : ℝ) ≤ R := by exact_mod_cast (le_max_right _ _).trans hR'
    rw [div_lt_iff₀ ha] at hR₀; nlinarith
  have hs : S ⊆ Low.blkR R := fun p hp => Low.mem_blkR_of_norm ha (by linarith [hrs p hp])
  obtain ⟨C, e, hC, hpv⟩ := Low.exists_per ha S x hx hr hrx hrs hR hRa
  have hsum := Low.sum_site hn hm ha S x hR hs C e hC hpv
  have hcard : (C.n : ℝ) = (Low.blkR R).card := by
    have h1 := Low.card_PIdx (ι := Fin S.card) hs
    rw [← Fintype.card_congr e, Fintype.card_fin, Fintype.card_fin] at h1
    linarith
  have hexc : frozenCost m n a S x + err R / 2 =
      C.n * (Gen.perEnergy m n C - Gen.e m n) := by
    have hc : (C.n : ℝ) ≠ 0 := by exact_mod_cast C.n_pos.ne'
    have h1 : 2 * (C.n * Gen.perEnergy m n C) = ∑ i, Gen.site C m n i := by
      rw [Gen.perEnergy_eq]; field_simp
    have h3 := P.dB_signed hn hm ha S x
    rw [SPair.dB, Fintype.card_fin, sub_self, mul_zero, sub_zero, mul_zero, sub_zero] at h3
    rw [hsum] at h1
    have h4 := congrArg ((C.n : ℝ) * ·) he
    rw [hcard] at h4
    unfold frozenCost err w z
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith only [h1, h3, h4, congrArg (fun t : ℝ => t * Gen.e m n) hcard]
  rw [hexc]
  have hnear := fun q hq => Low.near_iff ha S x hrx hR hs hRa C e hC hpv (q := q) hq
  have hinj : Function.Injective C.pts := fun i j h => C.incongruent i j (by
    rw [h, sub_self]; exact zero_mem _)
  have hcnt : (T.preimage C.pts hinj.injOn).card = T.card := by
    rw [Finset.card_preimage]
    congr 1
    exact Finset.filter_true_of_mem fun p hp => (hnear p (by linarith [hrt p hp])).2 (hT p hp).1
  rw [← hcnt]
  refine hper C _ fun i hi hh => ?_
  have hp := Finset.mem_preimage.mp hi
  refine (hT _ hp).2 (hh.congr_near ha ht' fun q hq => (hnear q ?_).1)
  have := norm_add_le (q - C.pts i) (C.pts i)
  rw [sub_add_cancel] at this
  linarith [hrt _ hp]

end LJ.Exp.Finite
