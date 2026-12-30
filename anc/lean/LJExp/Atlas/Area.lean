import LJExp.Atlas.Rotation

/-! # The signed area contribution at arbitrary particle count -/

open Finset Set Filter MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Dictionary Deformation Gap Pinned Comparison
open Labels (Stars)
open LJ.Exp.Vibration (compression weightSum weightSum_nonneg)

variable {N M j : ℕ} {d : Box} {p : Geometry} {f : Fiber N} {z : f.Space}
  {m n κ β t tp R : ℝ} {χ : ℝ → ℝ}

set_option maxHeartbeats 650000 in
lemma kept_strain (hf : f.Facts d p) (hz : z ∈ f.sites d p)
    (e : Fin M ≃ f.Survivors d p z) :
    f.k + Labels.strain p.q (coordinates e) ≤ 2 * strainCost f d p := by
  have hk : fixed f.s = Labels.border p.τ p.r (Gen.resc d.ℓ (f.X z)) :=
    Labels.Labelled.border_eq hz.2
  have hfail : Labels.failures p.τ₀ (Gen.resc d.ℓ (f.X z)) ≤ f.k := by
    rw [Fiber.k,Labels.failures,← Fintype.card_coe,← Nat.card_eq_fintype_card]
    let g := fun i : {i // ¬ Local.Hexagonal p.τ₀ (Gen.resc d.ℓ (f.X z)) i} =>
      (⟨i.1,by_contra fun h => i.2 (Labels.free_kept p.ok hk h)⟩ : Subtype (fixed f.s))
    exact Nat.card_le_card_of_injective g (fun _ _ he =>
      Subtype.ext (congrArg (fun j : Subtype (fixed f.s) => j.val) he))
  have hq : 0 ≤ p.q := by linarith [p.ok.tol,p.ok.pos,p.positive]
  have hq' : 39*p.q^2 ≤ 1 := by linarith only [pow_le_pow_left₀ hq p.ok.test 2]
  have h₁ := mul_le_mul hq' (Nat.cast_le.mpr hfail) (Nat.cast_nonneg _) zero_le_one
  have he : Labels.strain p.q (coordinates e) ≤
      Labels.strain p.q (Gen.resc d.ℓ (f.Y d p)) +
        39*p.q^2*Labels.failures p.τ₀ (Gen.resc d.ℓ (f.X z)) :=
    (strain_reindex e p.q (Labels.restrictTo p.τ₀ (Gen.resc d.ℓ (f.X z))
      (Gen.resc d.ℓ (f.Y d p)))).trans (Labels.trim_strain p.ok (hf.atMean hz).forward)
  unfold strainCost
  linarith only [he,h₁,Labels.strain_nonneg p.q (Gen.resc d.ℓ (f.Y d p))]

lemma mem_free {I : Type} [Fintype I] {K : I → Prop} {i : I} :
    i ∈ Faces.free K ↔ ¬K i := by simp [Faces.free]

set_option maxHeartbeats 650000 in
lemma radial_original (hf : f.Facts d p) (hz : z ∈ f.sites d p)
    (e : Fin M ≃ f.Survivors d p z) {P : Fin M → Prop}
    (s : Stars P p.q (coordinates e)) (hp : ∀ i, ¬anchors e i → ¬P i) :
    Faces.radial aLJ (coordinates e) (Faces.free (anchors e)) (Labels.nb s.f) =
      Faces.radial aLJ (Gen.resc d.ℓ (f.Y d p)) (Faces.free (fixed f.s))
        (Faces.select d.ℓ p.q (f.Y d p)) := by
  let K := fixed f.s
  let y := Gen.resc d.ℓ (f.Y d p)
  let ν := Faces.select d.ℓ p.q (f.Y d p)
  have hk : K = Labels.border p.τ p.r (Gen.resc d.ℓ (f.X z)) := Labels.Labelled.border_eq hz.2
  have hm := hf.atMean hz
  have hg : Faces.FansOn d.ℓ p.q (f.Y d p) (Faces.free K) ν :=
    Faces.select_on fun i hi => Faces.free_clean p.ok hm i (mem_free.mp hi)
  refine sum_bij (fun i _ => (e i).1)
    (fun i hi => mem_free.mpr ((mem_free (K := anchors e) (i := i)).mp hi))
    (fun _ _ _ _ he => e.injective (Subtype.ext he)) ?_ ?_
  · intro i hi
    have hii := mem_free.mp hi
    let j : f.Survivors d p z := ⟨i,Labels.free_kept p.ok hk hii⟩
    exact ⟨e.symm j,mem_filter.mpr ⟨mem_univ _,by
      rw [anchors,e.apply_symm_apply]; exact hii⟩,by rw [e.apply_symm_apply]⟩
  intro i hi
  have h₁ : ¬fixed f.s (e i).1 := (mem_free (K := anchors e) (i := i)).mp hi
  have h₂ := hg (e i).1 (mem_free.mpr h₁)
  obtain ⟨μ,hμ,hμ'⟩ := hm.trim_star p.ok hk (e i)
    (Labels.center_near (K := fixed f.s) (i := (e i).1) h₁ (by linarith [p.ok.radius])) h₂
  have he := hμ.map (y' := coordinates e) e.symm e.symm.bijective (by
    intro k l; simp [coordinates,Gen.resc,Labels.restrictTo])
  rw [e.symm_apply_apply] at he
  have hs := s.fits i (.inl (hp _ h₁))
  choose σ hσ using Labels.match_corner he hs p.ok.test
  have hin : Function.Injective σ := by
    intro a b h
    exact (Labels.relax hs p.ok.test).injective'
      ((hσ a).1.trans ((congrArg (fun k => e.symm (μ k)) h).trans (hσ b).1.symm))
  let u := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hin)
  refine Fintype.sum_equiv u _ _ fun k => ?_
  rw [(hσ k).1]
  change ‖y (e (e.symm (μ (σ k)))).1 - y (e i).1‖/aLJ-1 =
    ‖y (ν (e i).1 (σ k))-y (e i).1‖/aLJ-1
  rw [e.apply_symm_apply,hμ']

lemma signed_dilation (h : Regime d) (hf : f.Facts d p) (hz : z ∈ f.sites d p)
    (e : Fin M ≃ f.Survivors d p z) {P : Fin M → Prop}
    (s : Stars P p.q (coordinates e)) (hp : ∀ i, ¬anchors e i → ¬P i) :
    dilation s / 6 ≤ (keptArea f d p z - f.l)/2 + 2*strainCost f d p := by
  have hk : fixed f.s = Labels.border p.τ p.r (Gen.resc d.ℓ (f.X z)) :=
    Labels.Labelled.border_eq hz.2
  let K := fixed f.s
  let Y := f.Y d p
  let ν := Faces.select d.ℓ p.q Y
  have hg : Faces.FansOn d.ℓ p.q Y (Faces.free K) ν :=
    Faces.select_on fun i hi => Faces.free_clean p.ok (hf.atMean hz) i (mem_free.mp hi)
  have he : Faces.radial aLJ (Gen.resc d.ℓ Y) (Faces.free K) ν =
      Faces.radial d.ℓ Y (Faces.free K) ν := by
    have := aLJ_pos
    have hl := h.spacing
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [Labels.resc_norm hl]; field_simp
  have h₁ := dilation_upper s (anchors e)
  rw [radial_original hf hz e s hp,he] at h₁
  have h₂ := Faces.area_linear h.spacing p.ok.test hg
  rw [Faces.free_card,Faces.fixed_card] at h₂
  have ha : keptArea f d p z = Faces.normalized d.ℓ Y (Faces.free K) ν :=
    Faces.trim_eq p.ok (hf.atMean hz) hk
  have hcount : Labels.lCount K = f.l := by
    have h₃ := Labels.counts (fixed f.s)
    rw [Fintype.card_fin,k_eq] at h₃
    exact Nat.add_left_cancel (h₃.trans f.counts.symm)
  rw [hcount] at h₂
  change |Faces.normalized d.ℓ Y (Faces.free K) ν - f.l -
    1/3*Faces.radial d.ℓ Y (Faces.free K) ν| ≤ Labels.strain p.q (Gen.resc d.ℓ Y) +
      (Labels.kCount (fixed f.s):ℝ)/20 at h₂
  rw [← ha,k_eq] at h₂
  have h₃ : (Labels.kCount (anchors e):ℝ) ≤ f.k := Nat.cast_le.mpr (counts hz e).1
  change |keptArea f d p z - f.l - 1/3*Faces.radial d.ℓ Y (Faces.free K) ν| ≤
    Labels.strain p.q (Gen.resc d.ℓ Y) + (f.k:ℝ)/20 at h₂
  change _ ≤ _ + 2*((f.k:ℝ)+Labels.strain p.q (Gen.resc d.ℓ Y))
  linarith only [h₁,(abs_le.mp h₂).1,h₃,Labels.strain_nonneg p.q (Gen.resc d.ℓ Y),
    Nat.cast_nonneg (α := ℝ) f.k]

end LJ.Exp.Atlas
