import LJExp.Trial.Labels

/-! # Inserting the labelled trial density into the grand partition function

Permuted copies of the image of the admissible region are disjoint. Their number
cancels the factorial in `cI`, leaving precisely the area Jacobian `β⁻¹` per site.
-/

open Set MeasureTheory Filter
open scoped ENNReal

namespace LJ.Exp.Trial
open LJ LJ.Low LJ.Exp.Vibration LJ.Exp.Transport

noncomputable section

variable {M : ℕ} [NeZero M] {m n β μ ℓ r : ℝ}

private lemma unlabel {ι : Type} [Fintype ι] {A : Set (ι → Plane)} {D : Set Plane}
    (hA : MeasurableSet A) (hs : ∀ x ∈ A, ∀ i, x i ∈ D)
    (hu : ∀ x ∈ A, ∀ y ∈ A, ∀ σ : Equiv.Perm ι, (∀ i, x i = y (σ i)) → ∀ i, σ i = i)
    (F : Finset Plane → ℝ≥0∞) :
    ∫⁻ x in A, F (im x) ≤ cI D F := by
  classical
  let B := fun σ : Equiv.Perm ι => (fun x : ι → Plane => x ∘ σ) ⁻¹' A
  have hm (σ : Equiv.Perm ι) : MeasurableSet (B σ) :=
    (measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i)) hA
  have he (σ : Equiv.Perm ι) : ∫⁻ x in B σ, F (im x) = ∫⁻ x in A, F (im x) := by
    let T := MeasurableEquiv.piCongrLeft (fun _ : ι => Plane) σ
    have hT := volume_measurePreserving_piCongrLeft (fun _ : ι => Plane) σ
    have ht (x : ι → Plane) : T x ∘ σ = x :=
      funext fun i => Equiv.piCongrLeft_apply_apply (P := fun _ : ι => Plane) σ x i
    have hB : T ⁻¹' B σ = A := by ext x; exact iff_of_eq (congrArg (· ∈ A) (ht x))
    rw [← hT.setLIntegral_comp_preimage_emb T.measurableEmbedding (fun x => F (im x)) (B σ)]
    change ∫⁻ x in T ⁻¹' B σ, F (im (T x)) = _
    rw [hB]
    refine lintegral_congr fun x => congrArg F ?_
    ext z
    rw [mem_im, mem_im]
    have h (i) : T x (σ i) = x i := congrFun (ht x) i
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨σ.symm i, by rw [← h, σ.apply_symm_apply]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨σ i, h i⟩
  have hd : (↑(Finset.univ : Finset (Equiv.Perm ι)) : Set (Equiv.Perm ι)).PairwiseDisjoint B := by
    intro σ _ τ _ hστ
    refine Set.disjoint_left.mpr fun x hx hy => hστ ?_
    have h := hu (x ∘ σ) hx (x ∘ τ) hy (σ.trans τ.symm)
      (fun i => by simp)
    ext i
    exact τ.symm_apply_eq.mp (h i)
  have hle : ((Fintype.card ι).factorial : ℝ≥0∞) * ∫⁻ x in A, F (im x) ≤ cT ι D F := by
    have hsub : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm ι)), B σ) ⊆
        {x : ι → Plane | ∀ i, x i ∈ D} := by
      refine iUnion₂_subset fun σ _ x hx i => ?_
      simpa using hs (x ∘ σ) hx (σ.symm i)
    have h := lintegral_mono_set (μ := volume) (f := fun x => F (im x)) hsub
    rw [lintegral_biUnion_finset hd (fun σ _ => hm σ)] at h
    simpa only [cT, he, Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul] using h
  rw [cT_card] at hle
  refine le_trans ?_ (ENNReal.le_tsum (f := fun k => ((k.factorial : ℝ≥0∞))⁻¹ *
    cT (Fin k) D F) (Fintype.card ι))
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hle _)
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.factorial_ne_zero _))
    (ENNReal.natCast_ne_top _), one_mul]

def imageSet (β ℓ : ℝ) (A : Set (Tor M → Plane)) :=
  {x : Tor M → Plane | √β • (x - ref ℓ) ∈ A}

omit [NeZero M] in
lemma measurable_imageSet (β ℓ : ℝ) {A : Set (Tor M → Plane)} (hA : MeasurableSet A) :
    MeasurableSet (imageSet β ℓ A) :=
  ((measurable_id.sub_const (ref ℓ)).const_smul √β) hA

omit [NeZero M] in
lemma image_rep (hb : 0 < β) {A : Set (Tor M → Plane)} {x : Tor M → Plane}
    (hx : x ∈ imageSet β ℓ A) : ∃ u ∈ A, x = move β ℓ u := by
  refine ⟨_, hx, ?_⟩
  rw [move, inv_smul_smul₀ (Real.sqrt_pos.mpr hb).ne', add_sub_cancel]

def labelled (m n β μ : ℝ) (x : Tor M → Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (β * (μ * M ^ 2 - HF m n x)))

lemma measurable_labelled (m n β μ : ℝ) (M : ℕ) [NeZero M] :
    Measurable (labelled m n β μ (M := M)) :=
  (Real.measurable_exp.comp (((measurable_HF (ι := Tor M) m n).const_sub
    (μ * M ^ 2)).const_mul β)).ennreal_ofReal

private lemma scale_aux {ι : Type} [Fintype ι] {F : (ι → Plane) → ℝ≥0∞}
    (hF : Measurable F) (a : ι → Plane) (hb : 0 < β) :
    ∫⁻ u, F (a + (√β)⁻¹ • u) =
      ENNReal.ofReal (β ^ Fintype.card ι) * ∫⁻ x, F x := by
  have h₁ := lint_smul (volume : Measure (ι → Plane))
    (hF.comp (measurable_const.add measurable_id : Measurable fun x => a + x))
    (inv_pos.mpr (Real.sqrt_pos.mpr hb))
  simp only [Function.comp_apply, finrank_conf, inv_pow, inv_inv, pow_mul,
    Real.sq_sqrt hb.le] at h₁
  exact h₁.trans (congrArg (_ * ·) ((measurePreserving_add_left volume a).lintegral_comp hF))

lemma scale_integral (m n μ ℓ : ℝ) (hb : 0 < β)
    {A : Set (Tor M → Plane)} (hA : MeasurableSet A) :
    ∫⁻ u in A, labelled m n β μ (move β ℓ u) =
      ENNReal.ofReal (Real.exp ((M : ℝ) ^ 2 * Real.log β)) *
        ∫⁻ x in imageSet β ℓ A, labelled m n β μ x := by
  let F := (imageSet β ℓ A).indicator (labelled m n β μ)
  have hF : Measurable F := (measurable_labelled m n β μ M).indicator (measurable_imageSet β ℓ hA)
  have hs := Real.sqrt_pos.mpr hb
  have h₁ := scale_aux hF (ref ℓ) hb
  change ∫⁻ u, F (move β ℓ u) = ENNReal.ofReal _ * ∫⁻ x, F x at h₁
  have e (u) : F (move β ℓ u) = A.indicator (fun u => labelled m n β μ (move β ℓ u)) u := by
    have he : move β ℓ u ∈ imageSet β ℓ A ↔ u ∈ A := by
      change √β • (move β ℓ u - ref ℓ) ∈ A ↔ _
      rw [move, add_sub_cancel_left, smul_inv_smul₀ hs.ne']
    by_cases hu : u ∈ A
    · unfold F; rw [indicator_of_mem (he.mpr hu), indicator_of_mem hu]
    · unfold F; rw [indicator_of_notMem (mt he.mp hu), indicator_of_notMem hu]
  have h₂ : ∫⁻ x, F x = ∫⁻ x in imageSet β ℓ A, labelled m n β μ x :=
    lintegral_indicator (measurable_imageSet β ℓ hA) _
  simp only [e] at h₁
  rw [lintegral_indicator hA, h₂, card_tor] at h₁
  rw [← Nat.cast_pow, Real.exp_nat_mul, Real.exp_log hb]
  exact h₁

/-- The exact counting and scaling comparison. -/
theorem insert_trial (m n μ : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 4)
    (hb : 0 < β) (hl : 0 < ℓ) {D : Set Plane} {A : Set (Tor M → Plane)}
    (hA : MeasurableSet A) (hg : A ⊆ goodSet M (r * √β * ℓ / 2))
    (hd : ∀ u ∈ A, ∀ i, move β ℓ u i ∈ D) :
    ∫⁻ u in A, labelled m n β μ (move β ℓ u) ≤
      ENNReal.ofReal (Real.exp ((M : ℝ) ^ 2 * Real.log β)) * cI D (gW m n β μ) := by
  rw [scale_integral m n μ ℓ hb hA]
  have hm := measurable_imageSet β ℓ hA
  refine mul_le_mul_right (le_trans ?_ (unlabel hm ?_ ?_ (gW m n β μ))) _
  · refine le_of_eq (setLIntegral_congr_fun hm fun x hx => ?_)
    obtain ⟨u, hu, rfl⟩ := image_rep hb hx
    rw [gW_im _ _ _ _ (move_injective hr hr' hb hl (hg hu)), card_tor, Nat.cast_pow, labelled]
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := image_rep hb hx
    exact hd u hu
  · intro x hx y hy σ he
    obtain ⟨u, hu, rfl⟩ := image_rep hb hx
    obtain ⟨v, hv, rfl⟩ := image_rep hb hy
    exact unique_labels hr hr' hb hl (hg hu) (hg hv) σ he

end
end LJ.Exp.Trial
