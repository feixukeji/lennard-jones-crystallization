import LJExp.Faces.Mutual

/-!
# Comparing `J` with the free and good star sums

If every free site and its neighbours are good, all free flags are
complete. Each of the other sites accounts for at most two cell areas.
We also bound the cost of dropping the incomplete flags of good sites.
-/

open scoped Classical Real

noncomputable section
namespace LJ.Exp.Faces

open Labels (Fan Flag strain)

variable {ι : Type} {x : ι → Plane} {ν : Fan ι}
  {F G : Finset ι} {ℓ q L : ℝ}

lemma face_le (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x G ν)
    {z : Flag ι} (hz : z ∈ flags G) : weight x ν z ≤ √3/2 * ℓ^2 := by
  have hg := h z.1 (Finset.mem_product.mp hz).1
  have h1 := (abs_le.mp (face_linear ha hq hg z.2)).2
  have hb := stretch_bounds ha hg z.2
  have hb' := (stretch_bounds ha hg (z.2+1)).1
  apply (div_le_one (by positivity : 0 < √3/2 * ℓ^2)).mp
  have hs := pow_le_pow_left₀ hg.tau_nonneg hq 2
  linarith only [h1, (abs_le.mp hb.1).2, (abs_le.mp hb.2).2, (abs_le.mp hb').2, hs, hq]

private lemma sum_diff (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x G ν)
    {S T : Finset (Flag ι)} (hst : S ⊆ T) (ht : T ⊆ flags G) :
    let mass := fun A : Finset (Flag ι) => (∑ z ∈ A, weight x ν z) / 3 / (√3/2 * ℓ^2)
    0 ≤ mass T - mass S ∧ mass T - mass S ≤ ((T \ S).card : ℝ) / 3 := by
  dsimp only
  rw [← sub_div, ← sub_div, ← Finset.sum_sdiff_eq_sub hst]
  refine ⟨by unfold weight area; positivity, ?_⟩
  have h1 := Finset.sum_le_sum (s := T \ S) (fun z hz => face_le ha hq h
    (ht (Finset.mem_sdiff.mp hz).1))
  rw [Finset.sum_const,nsmul_eq_mul] at h1
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Geometric estimate used after the marked particles are removed.
The condition on neighbours is only needed for comparison to `J`. -/
theorem J_gap [Fintype ι] (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x G ν)
    (hf : F ⊆ G) (hn : ∀ i ∈ F, ∀ b, ν i b ∈ G) :
    0 ≤ J ℓ x G - normalized ℓ x F ν ∧
    J ℓ x G - normalized ℓ x F ν ≤ 2 * Fᶜ.card := by
  have hs : flags F ⊆ complete G ν := by
    intro z hz
    have hi := (Finset.mem_product.mp hz).1
    exact complete_mem.mpr ⟨hf hi, hn _ hi _, hn _ hi _⟩
  have ht : complete G ν ⊆ flags G := Finset.filter_subset _ _
  have hc : complete G ν \ flags F ⊆ flags Fᶜ := by
    intro z hz
    exact Finset.mem_product.mpr ⟨Finset.mem_compl.mpr fun hi =>
      (Finset.mem_sdiff.mp hz).2 (Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩),Finset.mem_univ _⟩
  have h1 := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card hc)
  unfold flags at h1
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_ofNat] at h1
  rw [J_eq ha hq h,normalized_eq]
  obtain ⟨h2,h3⟩ := sum_diff ha hq h hs ht
  exact ⟨h2,h3.trans (by unfold flags; linarith only [h1])⟩

theorem J_square (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x G ν)
    (hL : 0 ≤ L) (hx : Labels.Square 1 L x) : J ℓ x G ≤ (√3/2 * ℓ^2)⁻¹ * L^2 :=
  (J_le ha hq h).trans (normalized_square ha hq h hL hx)

variable [Fintype ι]

lemma incomplete_card (hq : q ≤ 1/50) (h : FansOn ℓ q x G ν) :
    ((flags G \ complete G ν).card : ℝ) ≤ 20 * Gᶜ.card := by
  let B := external G ν
  have hs : flags G \ complete G ν ⊆ B ∪ B.image (Labels.turn (-1)) := by
    rintro ⟨i,b⟩ hz
    obtain ⟨hg,hb⟩ := Finset.mem_sdiff.mp hz
    by_cases hi : ν i b ∈ G
    · have ht : ν i (b+1) ∉ G := fun ht =>
        hb (complete_mem.mpr ⟨(Finset.mem_product.mp hg).1,hi,ht⟩)
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,b+1),?_,?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(Finset.mem_product.mp hg).1,Finset.mem_univ _⟩,ht⟩
      · exact Prod.ext rfl (add_neg_cancel_right _ _)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hg,hi⟩)
  have h1 := Nat.cast_le (α := ℝ) |>.mpr ((Finset.card_le_card hs).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)))
  rw [Nat.cast_add] at h1
  unfold B at h1
  linarith [external_le hq h]

/-- Static version: the radial sum at the good sites approximates the
area of all mutually neighbouring good triples. -/
theorem J_linear (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x G ν) :
    |J ℓ x G - G.card - (1/3) * radial ℓ x G ν| ≤
      strain q (Gen.resc ℓ x) + 7 * Gᶜ.card := by
  have h1 : normalized ℓ x G ν - J ℓ x G ≤ ((flags G \ complete G ν).card : ℝ) / 3 := by
    rw [J_eq ha hq h,normalized_eq]
    exact (sum_diff ha hq h (Finset.filter_subset _ _) (Finset.Subset.refl _)).2
  have h2 := area_linear ha hq h
  change |normalized ℓ x G ν - G.card - (1/3) * radial ℓ x G ν| ≤ _ at h2
  rw [abs_le] at h2 ⊢
  constructor <;> linarith only [h2.1,h2.2,J_le ha hq h,h1,incomplete_card hq h,
    Nat.cast_nonneg (α := ℝ) Gᶜ.card]

end LJ.Exp.Faces
