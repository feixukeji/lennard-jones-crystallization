import LJExp.Finite.Exact.Residual

/-! # Convex clipping of a labelled class

The fixed coordinates determine a convex hull containing the entire mean.
Thus a class meeting a convex restriction can be estimated using its
unrestricted Boltzmann mean, with the actual clipped area.
-/

open MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary

variable {N : ℕ} {d : Box} {p : Geometry} {c : Fiber N} {Q : Set Plane}

private lemma cycle (x y : Fin 6 → ℝ) (h : ∀ i, x i*y (i+1) < x (i+1)*y i)
    (hx : ∀ i, x i ≤ 0) : False := by
  have h₁ (i) : x i < 0 := by
    refine (hx i).lt_of_ne ?_
    intro he
    have h₂ := h i
    have h₃ := h (i-1)
    rw [sub_add_cancel] at h₃
    rw [he,zero_mul] at h₂ h₃
    rcases le_total (y i) 0 with hy|hy
    · exact h₃.not_ge (mul_nonneg_of_nonpos_of_nonpos (hx _) hy)
    exact h₂.not_ge (mul_nonpos_of_nonpos_of_nonneg (hx _) hy)
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => y i/(-x i)) Finset.univ_nonempty
  have h₂ := (div_le_div_iff₀ (neg_pos.mpr (h₁ _)) (neg_pos.mpr (h₁ _))).mp
    (hi (i+1) (Finset.mem_univ _))
  linarith only [h i,h₂]

lemma fixed_max {x : Fin N → Plane} {i : Fin N} {f : Plane →L[ℝ] ℝ}
    (hf : f ≠ 0) (hi : ∀ j, f (x j) ≤ f (x i)) {ℓ q : ℝ} (hl : 0 < ℓ) :
    ¬ Local.Hexagonal q (Gen.resc ℓ x) i := by
  rintro ⟨ν,hν⟩
  let a := f (Local.dir 0)
  let b := f (Local.dir 1)
  let g := fun z : Plane => b*z 0-a*z 1
  have e (z : Plane) : f z = a*z 0+b*z 1 := by
    conv_lhs => rw [Local.eq_combo z]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; unfold a b; ring
  have hp : 0 < a^2+b^2 := by
    by_contra! h
    have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    exact hf (ContinuousLinearMap.ext fun z => by rw [e,ha,hb]; simp)
  let v := fun k => x (ν k) - x i
  refine cycle (f ∘ v) (g ∘ v) ?_ (fun k => by
    rw [Function.comp_apply,show v k = _ from rfl,map_sub]; exact sub_nonpos.mpr (hi _))
  intro k
  have h : 0 < Local.cross (v k) (v (k+1)) := (Labels.cross_iff hl _ _ _ _).mp (hν.ccw k)
  have h' := mul_pos hp h
  simp only [Function.comp_apply,e,g]
  unfold Local.cross at h'
  linarith only [h']

theorem mean_in_convex (hl : 0 < d.ℓ) (f : c.Facts d p) {z : c.Space}
    (hz : z ∈ c.sites d p) (hQ : Convex ℝ Q) (hx : ∀ i, c.X z i ∈ Q) :
    ∀ i, c.Y d p i ∈ Q := by
  intro i
  let x := c.Y d p
  let T := c.s.image x
  have hsub : (T : Set Plane) ⊆ Q := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    rw [show x j = c.X z j from c.X_same _ _ j hj]
    exact hx _
  refine convexHull_min hsub hQ ?_
  by_contra hn
  have hc : IsCompact (convexHull ℝ (T : Set Plane)) := T.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨g,v,hg,hv⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    hc.isClosed hn
  have hn' : Nonempty (Fin N) := ⟨i⟩
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image (fun j => g (x j)) Finset.univ_nonempty
  have hh (k) (hk : k ∈ c.s) : g (x k) < g (x i) :=
    (hg _ (subset_convexHull ℝ _ (show x k ∈ (T : Set Plane) from
      Finset.mem_image_of_mem x hk))).trans hv
  have hne : g ≠ 0 := by
    obtain ⟨k,hk⟩ := Labels.bad_exists p.ok.test (Gen.resc d.ℓ x)
    have h₁ := hh k (by by_contra hs; exact hk (Faces.free_clean p.ok (f.atMean hz) _ hs))
    intro e; rw [e] at h₁; exact lt_irrefl _ h₁
  have hnj : j ∉ c.s := fun h => (hh j h).not_ge (hj _ (Finset.mem_univ _))
  exact fixed_max hne (fun k => hj k (Finset.mem_univ _)) hl
    (Faces.free_clean p.ok (f.atMean hz) j hnj)

lemma clipped_area (hl : 0 < d.ℓ) (f : c.Facts d p) {z : c.Space}
    (hz : z ∈ c.sites d p) (hQ : Convex ℝ Q) (hm : MeasurableSet Q) (hv : volume Q ≠ ⊤)
    (hx : ∀ i, c.X z i ∈ Q) :
    Comparison.keptArea c d p z ≤ rT d.m d.n d.t * (volume Q).toReal := by
  have hk : fixed c.s = Labels.border p.τ p.r (Gen.resc d.ℓ (c.X z)) :=
    Labels.Labelled.border_eq hz.2
  rw [Comparison.keptArea,Faces.trim_eq p.ok (f.atMean hz) hk,Faces.freeArea,Faces.normalized,
    rT,inv_mul_eq_div]
  refine div_le_div_of_nonneg_right (Faces.convex_area_real hl p.ok.test
    (Faces.select_on ?_) hQ hm hv (mean_in_convex hl f hz hQ hx)) (by positivity)
  have hfree (K : Fin N → Prop) (i) (hi : i ∈ Faces.free K) : ¬K i := (Finset.mem_filter.mp hi).2
  exact fun i hi => Faces.free_clean p.ok (f.atMean hz) i (hfree _ _ hi)

end LJ.Exp.Finite.Exact
