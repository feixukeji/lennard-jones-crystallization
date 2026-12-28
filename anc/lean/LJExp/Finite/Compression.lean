import LJExp.Finite.Static

/-!
# Uniformity in the compression of a frozen crystal

For a stretch `r ≥ 1` the pair potential satisfies an exact three-scale
identity. Applying it to the mobile excess, and using nonnegativity at the
further compressed spacing `ℓ / r`, costs a factor at most two. In particular
the constant supplied by the optimal-spacing result is independent of `t`.
-/

open Set

namespace LJ.Exp.Finite

open Low (Site HB sites)
open Local (withFrozen)

variable {m n r ℓ : ℝ} {S : Finset Site}

lemma stretch_V (m n : ℝ) (hr : 0 < r) (x y : Plane) :
    Gen.V m n ‖r • x - r • y‖ +
      (r ^ (-m) * r ^ (-n)) * Gen.V m n ‖r⁻¹ • x - r⁻¹ • y‖ =
      (r ^ (-m) + r ^ (-n)) * Gen.V m n ‖x - y‖ := by
  have hm : r ^ (-m) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hn : r ^ (-n) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  simp only [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    Gen.V, Real.mul_rpow hr.le (norm_nonneg _), Real.mul_rpow (inv_nonneg.mpr hr.le) (norm_nonneg _),
    Real.inv_rpow hr.le]
  field_simp
  ring

lemma stretch_HB (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) (hr : 0 < r)
    (S : Finset Site) {ι : Type} [Fintype ι] (x : ι → Plane) :
    HB m n (r * ℓ) S (r • x) +
      (r ^ (-m) * r ^ (-n)) * HB m n (r⁻¹ * ℓ) S (r⁻¹ • x) =
      (r ^ (-m) + r ^ (-n)) * HB m n ℓ S x := by
  let A := r ^ (-m) * r ^ (-n)
  let B := r ^ (-m) + r ^ (-n)
  let f := fun (a : ℝ) (z : ι → Plane) (i : ι) (p : {p : Site // p ∉ S}) =>
    Gen.V m n ‖z i - triPoint a p.1‖
  have hf : ∀ a : ℝ, 0 < a → ∀ z i, Summable (f a z i) :=
    fun a ha z i => (Low.summable_V hn hm ha (z i)).subtype _
  have he : ∀ i : ι, (∑' p, f (r * ℓ) (r • x) i p) +
      A * (∑' p, f (r⁻¹ * ℓ) (r⁻¹ • x) i p) = B * ∑' p, f ℓ x i p := by
    intro i
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hf _ (by positivity) _ _).tsum_add
      ((hf _ (by positivity) _ _).mul_left _)]
    refine tsum_congr fun p => ?_
    simp only [f, Pi.smul_apply, Low.triPoint_scale]
    exact stretch_V m n hr _ _
  have he' := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at he'
  have hp := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => stretch_V m n hr (x i) (x j)))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hp
  unfold A B f at he'
  simp only [HB, Pi.smul_apply] at he' ⊢
  linarith only [he', hp]

lemma stretch_frozen (r ℓ : ℝ) (S : Finset Site) {ι : Type} (x : ι → Plane) :
    withFrozen (r * ℓ) S (r • x) = r • withFrozen ℓ S x := by
  funext k
  rcases k with i | p
  · rfl
  · exact Low.triPoint_scale _ _ _

lemma frozenCost_nonneg (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ)
    (hle : ℓ ≤ Gen.spacing m n) {x : Fin S.card → Plane}
    (hx : Function.Injective (withFrozen ℓ S x)) : 0 ≤ frozenCost m n ℓ S x := by
  obtain ⟨P, -, c, -, h⟩ := Low.exists_good hn hm hℓ hle
  have h1 := (h S x hx).nonneg
  rw [Low.SPair.dB, Fintype.card_fin, sub_self, mul_zero, sub_zero] at h1
  exact h1

lemma cost_compare (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) (hr : 1 ≤ r)
    (hle : ℓ ≤ Gen.spacing m n) {x : Fin S.card → Plane}
    (hx : Function.Injective (withFrozen ℓ S x)) :
    frozenCost m n (r * ℓ) S (r • x) ≤ 2 * frozenCost m n ℓ S x := by
  have hr0 : 0 < r := by linarith
  have hr' : 0 < r⁻¹ := by positivity
  have h1 := frozenCost_nonneg hn hm hℓ hle hx
  have h2 : 0 ≤ frozenCost m n (r⁻¹ * ℓ) S (r⁻¹ • x) := by
    refine frozenCost_nonneg hn hm (by positivity)
      ((mul_le_of_le_one_left hℓ.le (inv_le_one_of_one_le₀ hr)).trans hle) ?_
    rw [stretch_frozen]
    exact (smul_right_injective Plane hr'.ne').comp hx
  have he : ∀ t : ℝ, sites (t * ℓ) S = t • sites ℓ S :=
    fun t => funext fun i => Low.triPoint_scale t ℓ i.1
  have hm' := Real.rpow_le_one_of_one_le_of_nonpos hr (show -m ≤ 0 by linarith)
  have hn' := Real.rpow_le_one_of_one_le_of_nonpos hr (show -n ≤ 0 by linarith)
  have h3 := mul_le_mul_of_nonneg_right (add_le_add hm' hn') h1
  have h4 := mul_nonneg (show 0 ≤ r ^ (-m) * r ^ (-n) by positivity) h2
  unfold frozenCost at h3 h4 ⊢
  rw [he] at h4 ⊢
  linarith only [h3, h4, stretch_HB hn hm hℓ hr0 S x, stretch_HB hn hm hℓ hr0 S (sites ℓ S)]

theorem static_frozen_all {τ : ℝ} (hn : 2 < n) (hm : n < m) (ht : 0 < τ) (ht' : τ ≤ 1 / 50) :
    ∃ K : ℝ, 0 < K ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ Gen.spacing m n → ∀ S : Finset Site,
    ∀ x : Fin S.card → Plane, Function.Injective (withFrozen ℓ S x) →
    ∀ T : Finset (Fin S.card ⊕ {p : Site // p ∉ S}),
      (∀ i ∈ T, ¬ Local.Hexagonal τ (Gen.resc ℓ (withFrozen ℓ S x)) i) →
      (T.card : ℝ) ≤ K * frozenCost m n ℓ S x := by
  classical
  obtain ⟨K, hK, h⟩ := static_frozen_opt hn hm ht ht'
  refine ⟨2 * K, by positivity, fun ℓ hℓ hle S x hx T hT => ?_⟩
  let a := Gen.spacing m n
  have ha : 0 < a := Gen.spacing_pos hn hm
  let r := a / ℓ
  have hr : 1 ≤ r := (one_le_div hℓ).mpr hle
  have hr0 : 0 < r := by linarith
  have e : r * ℓ = a := div_mul_cancel₀ _ hℓ.ne'
  let y := withFrozen a S (r • x)
  have he : y = r • withFrozen ℓ S x := by rw [← stretch_frozen, e]
  have hy : Function.Injective y := by rw [he]; exact (smul_right_injective Plane hr0.ne').comp hx
  have hz : Gen.resc a y = Gen.resc ℓ (withFrozen ℓ S x) := by
    funext k
    simp only [he, Gen.resc, Pi.smul_apply, smul_smul, show aLJ / a * r = aLJ / ℓ by unfold r; field_simp]
  rw [← hz] at hT
  have h1 := h S (r • x) hy (T.image y) (by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨⟨i, rfl⟩, fun hh => hT i hi (labelled_hex ha hy hh)⟩)
  rw [Finset.card_image_of_injective _ hy] at h1
  have h2 := cost_compare hn hm hℓ hr hle hx
  rw [e] at h2
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 hK.le).trans (le_of_eq (by ring)))

/-- Here even fixed witnesses are controlled by excess, so no boundary term
is required. This is useful for the disjoint-disc trial. -/
theorem static_frozen {R ε : ℝ} (hn : 2 < n) (hm : n < m) (hR : 0 < R) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ Gen.spacing m n → ∀ S : Finset Site,
    ∀ x : Fin S.card → Plane, Function.Injective (withFrozen ℓ S x) →
      frozenDef m n ℓ R ε S x * S.card ≤ K * frozenCost m n ℓ S x := by
  classical
  let a := Gen.spacing m n
  have ha : 0 < a := Gen.spacing_pos hn hm
  obtain ⟨τ, d, ht, ht', hd, h⟩ := parameters ha hR hε
  obtain ⟨K, hK, hk⟩ := static_frozen_all hn hm ht ht'
  let M := (1 + 2 * d / Local.d0) ^ 2
  have hM : 0 ≤ M := sq_nonneg _
  refine ⟨(1 + M) * K, by positivity, fun ℓ hℓ hle S x hx => ?_⟩
  let z := fun i => (a / ℓ) • withFrozen ℓ S x i
  let y := Gen.resc ℓ (withFrozen ℓ S x)
  have he : Gen.resc a z = y := by
    funext k
    simp only [z, y, Gen.resc, smul_smul, show aLJ / a * (a / ℓ) = aLJ / ℓ by field_simp]
  let T := Finset.univ.filter fun i : Fin S.card => ¬ Gen.Regular a R ε z (Sum.inl i)
  let T₀ := T.filter fun i => ¬ Local.Hexagonal τ y (Sum.inl i)
  let T₁ := T.filter fun i => Local.Hexagonal τ y (Sum.inl i)
  have h₀ : (T₀.card : ℝ) ≤ K * frozenCost m n ℓ S x := by
    have h0 := hk ℓ hℓ hle S x hx (T₀.image Sum.inl) fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact (Finset.mem_filter.mp hi).2
    rwa [Finset.card_image_of_injective _ Sum.inl_injective] at h0
  have hw : ∀ i : T₁, ∃ j, ¬ Local.Hexagonal τ y j ∧ ‖y j - y (Sum.inl i.1)‖ ≤ d := by
    intro i
    have h1 := h z (Sum.inl i.1) (Finset.mem_filter.mp (Finset.mem_filter.mp i.2).1).2
    rwa [he] at h1
  choose w hw' using hw
  let A := T₁.attach.image w
  have hA : (A.card : ℝ) ≤ K * frozenCost m n ℓ S x := hk ℓ hℓ hle S x hx A fun j hj => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
    exact (hw' i).1
  have h₁ : (T₁.card : ℝ) ≤ A.card * M := by
    refine pack_union T₁ (fun i => y (Sum.inl i)) Local.d0_pos ?_ hd A y ?_
    · intro i _ j hj hij
      obtain ⟨_, hν⟩ := (Finset.mem_filter.mp hj).2
      exact Local.d0_le_iff.mpr (hν.le_dist ht' (j := Sum.inl i) (fun h' => hij (Sum.inl.inj h')))
    · intro i hi
      exact ⟨w ⟨i, hi⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
        by rw [norm_sub_rev]; exact (hw' ⟨i, hi⟩).2⟩
  have hT : (T.card : ℝ) = T₁.card + (T₀.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := T)
      (p := fun i => Local.Hexagonal τ y (Sum.inl i))).symm
  rw [frozenDef, Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (T.card : ℝ) / S.card * S.card ≤ _
  have hT' : (T.card : ℝ) / S.card * S.card ≤ T.card := by
    by_cases h0 : (S.card : ℝ) = 0
    · rw [h0, mul_zero]; exact Nat.cast_nonneg _
    · rw [div_mul_cancel₀ _ h0]
  refine hT'.trans ?_
  linarith only [hT, h₀, h₁, mul_le_mul_of_nonneg_right hA hM]

end LJ.Exp.Finite
