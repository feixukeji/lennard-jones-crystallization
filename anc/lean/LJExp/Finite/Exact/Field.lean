import LJExp.Finite.Exact.Tiles

/-!
# Removing the frozen field on interior squares

An adjustment of the common chemical potential pays the entire far field.
On boundary squares use a higher auxiliary chemical potential and the
static estimate. This avoids any local moment assumption on the mobile law.
-/

open MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site im cI dcy HexS)
open Pinned (ee ee_mono)

variable {m n a ℓ u β s θ μ τ t D : ℝ} {Λ : Set Plane} {S : Finset Site} {j : Site}

private lemma far_decay (hn : 2 < n) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ ℓ : ℝ, a ≤ ℓ → ∀ u : ℝ, 1 ≤ u →
    ∀ S : Finset Site, ∀ x : Plane, (∀ q ∉ S, 4*ℓ*u < ‖x-triPoint ℓ q‖) →
    ∑' q : {p : Site // p ∉ S}, dcy n (x-triPoint ℓ q.val) ≤ C * bn n u := by
  obtain ⟨C,hC,h⟩ := cut_lattice hn
  let A := (a/4)^(-n)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨C*A,by positivity,?_⟩
  intro ℓ hℓ u hu S x hx
  have hu' := zero_lt_one.trans_le hu
  have hl := ha.trans_le hℓ
  obtain ⟨p,hp⟩ := nearest hl x
  have hp' := Low.voronoi_dist hl hp
  let g := fun d : Site => if u ≤ (Gen.supN d:ℝ) then A*(Gen.supN d:ℝ)^(-n) else 0
  have hg (d) : 0 ≤ g d := by unfold g; split <;> positivity
  obtain ⟨hs,hb⟩ := h u hu A hA.le g hg (by simp [g,Gen.supN,not_le.mpr hu']) (by
    intro d _
    unfold g
    split
    · rename_i hd; rw [min_eq_left ((one_le_div hu').mpr hd),mul_one]
    · positivity)
  rw [← Low.tsum_site_sub g p] at hb
  have hs' : Summable (fun q => g (p-q)) := (Equiv.subLeft p).summable_iff.mpr hs
  refine le_trans ?_ (le_trans (Summable.tsum_subtype_le (fun q => g (p-q))
    {q | q ∉ S} (fun _ => hg _) hs') hb)
  refine ((Low.summable_dcy hl hn x).subtype _).tsum_le_tsum (fun q => ?_) (hs'.subtype _)
  have h₁ := hx q.val q.2
  have h₂ := norm_sub_le_norm_sub_add_norm_sub x (triPoint ℓ p) (triPoint ℓ q.val)
  have h₃ := norm_sub_le_norm_sub_add_norm_sub (triPoint ℓ p) x (triPoint ℓ q.val)
  rw [norm_sub_rev (triPoint ℓ p) x] at h₃
  rw [← Low.triPoint_sub',Gen.triPoint_one_norm _ hl] at h₂ h₃
  have h₄ := le_mul_of_one_le_right hl.le hu
  have h₅ : u ≤ (Gen.supN (p-q.val):ℝ) := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [hl,h₁,h₂,hp',h₄,mul_le_mul_of_nonneg_left (tri_le_supN (p-q.val)) hl.le]
  change dcy n (x-triPoint ℓ q.val) ≤ g (p-q.val)
  unfold g
  rw [ite_eq_left h₅]
  unfold A
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  have h₆ := hu'.trans_le h₅
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  linarith only [hl,h₁,h₃,hp',h₄,mul_le_mul_of_nonneg_left (supN_le_norm (p-q.val)) hl.le,
    mul_le_mul_of_nonneg_right hℓ h₆.le]

theorem field_bounds (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ ℓ : ℝ, a ≤ ℓ → ∀ S : Finset Site, ∀ x : Plane,
      -A ≤ frozenPotential m n ℓ S x ∧
      ∀ u : ℝ, 1 ≤ u → (∀ q ∉ S, 4*ℓ*u < ‖x-triPoint ℓ q‖) →
        -(D*bn n u) ≤ frozenPotential m n ℓ S x := by
  obtain ⟨B,hB,h⟩ := Low.V_ge_dcy hn hm
  obtain ⟨K,hK,h₁⟩ := dcy_uniform hn ha
  obtain ⟨C,hC,h₂⟩ := far_decay hn ha
  refine ⟨(B+1)*K,(B+1)*C,by positivity,by positivity,?_⟩
  intro ℓ hℓ S x
  have hl := ha.trans_le hℓ
  have h₃ : -((B+1)*(∑' q : {p : Site // p ∉ S}, dcy n (x-triPoint ℓ q.val))) ≤
      frozenPotential m n ℓ S x := by
    rw [← tsum_mul_left,← tsum_neg]
    refine Summable.tsum_le_tsum (fun q => ?_)
      ((((Low.summable_dcy hl hn x).subtype _).mul_left _).neg) ((Low.summable_V hn hm hl x).subtype _)
    exact le_trans (by linarith [Low.dcy_pos n (x-triPoint ℓ q.val)]) (h _)
  constructor
  · refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (by positivity))) h₃
    rw [Low.tsum_notMem (Low.summable_dcy hl hn x) S]
    exact (sub_le_self _ (Finset.sum_nonneg fun _ _ => (Low.dcy_pos _ _).le)).trans (h₁ ℓ hℓ x)
  · intro u hu hx
    rw [mul_assoc]
    exact (neg_le_neg (mul_le_mul_of_nonneg_left (h₂ ℓ hℓ u hu S x hx) (by positivity))).trans h₃

lemma clear_weight (hl : 0 < ℓ) (hu : 1 ≤ u) (hb : 0 < β) (ht : 0 ≤ θ)
    (hΛ : MeasurableSet Λ) (hc : clear ℓ u s S j)
    (hf : ∀ x, (∀ q ∉ S, 4*ℓ*u < ‖x-triPoint ℓ q‖) →
        -(D*bn n u) ≤ frozenPotential m n ℓ S x) :
    cI (tile Λ u s j) (localWeight m n β ℓ τ θ (μ-β*(D*bn n u))
        (frozenSites ℓ S) (frozenPotential m n ℓ S)) ≤
      cI (tile Λ u s j) (localWeight m n β ℓ τ θ μ ∅ 0) := by
  refine Low.cI_mono (tile_measurable hΛ _ _ _) fun X hX => ee_mono (Finset.sum_le_sum fun x hx => ?_)
  have hd := hc x (hX hx).2
  have h₁ : HexS ℓ τ ((X : Set Plane) ∪ ∅) x → HexS ℓ τ ((X : Set Plane) ∪ frozenSites ℓ S) x := by
    apply Low.HexS.of_subset (union_subset_union (Subset.refl _) (empty_subset _))
    rintro y (hy|⟨q,rfl⟩) h
    · exact .inl hy
    rw [norm_sub_rev] at h
    dsimp at h
    exfalso
    nlinarith [hd q.val q.2]
  have h₂ : bad ℓ τ (frozenSites ℓ S) X x ≤ bad ℓ τ ∅ X x := by
    unfold bad; split_ifs <;> norm_num; tauto
  rw [Pi.zero_apply]
  linarith only [mul_le_mul_of_nonneg_left h₂ (mul_nonneg ht hb.le),
    mul_le_mul_of_nonneg_left (hf x hd) hb.le]

lemma rough_free (hn : 2 < n) (hm : n < m) (hu : 1 ≤ u) (hb : 1 ≤ β) (ht : 1 < t)
    (ℓ τ : ℝ) :
    cI (tile Λ u s j) (localWeight m n β ℓ τ 0 (β*muT m n t) ∅ 0) ≤
      ee ((4*pT m n t+1)*β*u^2) := by
  let W := localWeight m n β ℓ τ 0 (β*muT m n t) ∅ 0
  let A := β*pT m n t*(u+1)^2
  have hu' := zero_lt_one.trans_le hu
  have hb' := zero_lt_one.trans_le hb
  have h : cI (Local.square 0 u) W ≤ ee A * cI (Local.square 0 u) (fun _ => 1) := by
    rw [← Low.cI_const_mul (show ee A ≠ ⊤ from ENNReal.ofReal_ne_top)]
    refine Low.cI_mono (Local.measurableSet_square _ _) fun X hX => ?_
    let e := (Fintype.equivFin X).symm
    let x := Subtype.val ∘ e
    have hi : Function.Injective x := Subtype.val_injective.comp e.injective
    have he : im x = X := by
      ext z
      rw [Low.mem_im]
      exact ⟨fun ⟨i,h⟩ => h ▸ (e i).2,fun hz => ⟨e.symm ⟨z,hz⟩,by simp [x]⟩⟩
    have h₁ := Comparison.square_static hn hm ht hu'.le hi (fun i k => by
      have hh := hX (e i).2 k
      simp only [PiLp.zero_apply,zero_add] at hh
      exact ⟨hh.1,hh.2.le⟩)
    rw [← Low.EF_im hn hm hi,he,Fintype.card_coe] at h₁
    rw [mul_one]
    apply ee_mono
    rw [score_eq]
    simp only [Pi.zero_apply,Finset.sum_const_zero]
    unfold A
    linarith only [mul_nonneg hb'.le h₁]
  refine (Low.cI_mono_set (tile_subset hu') W).trans (le_trans (le_of_eq
    (Low.cI_translate _ _ fun I _ x => free_translate _ _ _ _ _ _ _ _ x)) (h.trans ?_))
  refine (mul_le_mul_right (cI_one_le (sq_nonneg _) (Local.volume_square _ hu'.le).le) _).trans ?_
  change ee A * ee (u^2) ≤ _
  rw [← ee_add]
  have hp := mul_nonneg (rT_pos hn hm (zero_lt_one.trans ht)).le (gT_nonneg hn hm ht.le)
  apply ee_mono
  unfold A pT
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg u),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith : u+1 ≤ 2*u) 2)
      (mul_nonneg hb'.le hp)]

theorem rim_weight (hn : 2 < n) (hm : n < m) (A M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u β θ μ : ℝ}, 1 ≤ u → 1 ≤ β → 0 ≤ θ → θ ≤ 1 → μ ≤ β*M →
    ∀ {ℓ τ : ℝ} {S : Finset Site}, (∀ x, -A ≤ frozenPotential m n ℓ S x) →
    ∀ {Λ : Set Plane}, MeasurableSet Λ → ∀ s j,
      cI (tile Λ u s j) (localWeight m n β ℓ τ θ μ (frozenSites ℓ S) (frozenPotential m n ℓ S)) ≤
        ee (C*β*u^2) := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := exists_unique_t hn hm (show Gen.e m n < max (Gen.e m n+1) (M+A+1) by
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _))
  have hp : 0 ≤ pT m n t := mul_nonneg (rT_pos hn hm (zero_lt_one.trans ht)).le (gT_nonneg hn hm ht.le)
  refine ⟨4*pT m n t+1,by positivity,?_⟩
  intro u β θ μ hu hb ht₀ ht₁ hμ ℓ τ S hV Λ hΛ s j
  have hb' := zero_lt_one.trans_le hb
  refine le_trans (Low.cI_mono (tile_measurable hΛ _ _ _) ?_) (rough_free hn hm hu hb ht ℓ τ)
  intro X _
  refine ee_mono (Finset.sum_le_sum fun x _ => ?_)
  have h : bad ℓ τ (frozenSites ℓ S) X x ≤ 1 := by unfold bad; split <;> norm_num
  rw [Pi.zero_apply,he]
  linarith only [hμ,mul_le_mul_of_nonneg_left (hV x) hb'.le,
    mul_le_mul_of_nonneg_left h (mul_nonneg ht₀ hb'.le),
    mul_le_mul_of_nonneg_right ht₁ hb'.le,
    mul_le_mul_of_nonneg_left (le_max_right (Gen.e m n+1) (M+A+1)) hb'.le]

end LJ.Exp.Finite.Exact
