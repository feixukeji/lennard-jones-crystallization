import LJExp.Dictionary.Fiber
import LJExp.Dictionary.Law

/-! # Actual Boltzmann means on the free coordinates

The density here is `exp (-β E)` on the class, with the excess
restriction only in the restricted mode. Its normalisation is pushed forward by `X` to the law on
all `N` labelled sites. The reward will be bounded outside this density.
-/

open Function MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Dictionary.Fiber
open LJ LJ.Local

variable {N : ℕ} (c : Fiber N) {d : Box} {p : Geometry}

def g (d : Box) (z : c.Space) := Real.exp (0 - d.β * Gen.energy d.m d.n (c.X z))
def Z (d : Box) (p : Geometry) := ∫ z in c.sites d p, c.g d z
def law (d : Box) (p : Geometry) := normal (c.sites d p) (c.g d)
def y (d : Box) (p : Geometry) := ∫ z, z ∂c.law d p
def Y (d : Box) (p : Geometry) := c.X (c.y d p)
def full (d : Box) (p : Geometry) := (c.law d p).map c.X

lemma integrals (h : Regime d) (hv : volume (c.sites d p) ≠ 0) :
    Law (c.sites d p) (c.g d) := by
  obtain ⟨K,hK⟩ := Low.energy_lb h.hn h.hm N
  have hg : Measurable (c.g d) :=
    (measurable_const.sub (((energy_measurable h).comp c.X_measurable).const_mul d.β)).exp
  refine Law.of_bound (c.sites_borel h p) (c.sites_bounded h p) hv hg
    (fun _ => Real.exp_pos _) (Real.exp (d.β*K)) ?_
  intro z
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (hK (c.X z)) h.hb.le])

lemma full_mean (hl : Law (c.sites d p) (c.g d)) :
    (∫ x, x ∂c.full d p) = c.Y d p := by
  have : IsProbabilityMeasure (c.law d p) := hl.probability
  have hi : Integrable id (c.law d p) := hl.moment
  have hT : Integrable (fun z => c.T z) (c.law d p) := c.T.integrable_comp hi
  have he : (∫ z, c.T z ∂c.law d p) = c.T (c.y d p) := c.T.integral_comp_comm hi
  rw [full,integral_map (f := fun x => x) c.X_measurable.aemeasurable
    measurable_id.aestronglyMeasurable]
  change (∫ z, c.X z ∂c.law d p) = c.X (c.y d p)
  rw [show (fun z => c.X z) = (fun z => c.X 0 + c.T z) from funext c.X_affine,
    c.X_affine (c.y d p)]
  rw [integral_add (integrable_const _) hT,integral_const,probReal_univ,one_smul,he]

lemma full_supported (hl : Law (c.sites d p) (c.g d)) (z : c.Space) :
    ∀ᵐ x ∂c.full d p, Physical d p c.s c.w.val x ∧ Labels.Same (fixed c.s) (c.X z) x := by
  have hs : MeasurableSet {x | Labels.Same (fixed c.s) (c.X z) x} := by
    have e : {x | Labels.Same (fixed c.s) (c.X z) x} =
        ⋂ i : c.s, {x : Fin N → Plane | x i.val = c.X z i.val} := by
      ext x; simp only [mem_iInter,mem_ofPred_eq]
      exact ⟨fun hx i => hx i i.2,fun hx i hi => hx ⟨i,hi⟩⟩
    rw [e]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  apply (ae_map_iff c.X_measurable.aemeasurable
    ((Labels.physical_borel _ _ _ _ _ _ _).inter hs)).mpr
  exact hl.supported.mono fun u hu => ⟨hu.2,c.X_same z u⟩

def MeanGeometry (d : Box) (p : Geometry) (z : c.Space) :=
  Labels.AtMean (fixed c.s) p.τ p.τ₀ p.q p.r p.δ (aLJ/d.ℓ*2) d.L c.w.val
      (Gen.resc d.ℓ (c.X z)) (Gen.resc d.ℓ (c.Y d p)) ∧
    Labels.Relative p.δ (c.X z) (c.Y d p) ∧
    Labels.Relative (p.δ/(1-p.δ)) (c.Y d p) (c.X z)

theorem mean_geometry (h : Regime d) (hl : Law (c.sites d p) (c.g d))
    {z : c.Space} (hz : z ∈ c.sites d p) : c.MeanGeometry d p z := by
  have : IsProbabilityMeasure (c.law d p) := hl.probability
  have : IsProbabilityMeasure (c.full d p) :=
    (Measure.isProbabilityMeasure_map_iff c.X_measurable.aemeasurable).mpr inferInstance
  have hg := Labels.physical_mean h.spacing p.ok h.side (by norm_num : (0:ℝ) ≤ 2)
    hz.2 (c.physical_bounded h hz) (c.full_supported hl z)
  rw [c.full_mean hl] at hg
  exact hg

lemma mean_square (hl : Law (c.sites d p) (c.g d)) (i : Fin N) :
    c.Y d p i ∈ LowStatement.squareBox d.L := by
  have : IsProbabilityMeasure (c.law d p) := hl.probability
  have hi : Integrable id (c.law d p) := hl.moment
  have hi' : Integrable (fun z => c.X z) (c.law d p) := by
    rw [show (fun z => c.X z) = (fun z => c.X 0 + c.T z) from funext c.X_affine]
    exact (integrable_const _).add (c.T.integrable_comp hi)
  intro j
  let H : (Fin N → Plane) →L[ℝ] ℝ :=
    (EuclideanSpace.proj j).comp (ContinuousLinearMap.proj i)
  have hu : ∀ᵐ z ∂c.law d p, 0 ≤ H (c.X z) ∧ H (c.X z) ≤ d.L := by
    apply hl.supported.mono
    intro z hz
    have h := hz.1.2.1 i j
    simp only [PiLp.zero_apply,zero_add] at h
    exact ⟨h.1,h.2.le⟩
  have h1 := integral_nonneg_of_ae (hu.mono fun _ hz => hz.1)
  have h2 := integral_mono_ae (H.integrable_comp hi') (integrable_const d.L)
    (hu.mono fun _ hz => hz.2)
  have he : (∫ z, H (c.X z) ∂c.law d p) = H (c.Y d p) := by
    rw [H.integral_comp_comm hi',← c.full_mean hl,full,
      integral_map (f := fun x => x) c.X_measurable.aemeasurable measurable_id.aestronglyMeasurable]
  rw [integral_const,probReal_univ,one_smul] at h2
  exact ⟨h1.trans_eq he,he.symm.trans_le h2⟩

theorem mean_injective (h : Regime d) (hl : Law (c.sites d p) (c.g d))
    (hv : volume (c.sites d p) ≠ 0) : Injective (c.Y d p) := by
  obtain ⟨z,hz⟩ := nonempty_of_measure_ne_zero hv
  intro i j he
  by_contra hn
  have h1 := (c.mean_geometry h hl hz).2.1.lower j i
  rw [he,sub_self,norm_zero] at h1
  exact (mul_pos (by linarith [p.ok.upper] : 0 < 1-p.δ)
    (norm_sub_pos_iff.mpr (hz.1.1.ne hn))).not_ge h1

lemma perturb (d : Box) (p : Geometry) (z : c.Space) :
    c.Y d p + c.T (z-c.y d p) = c.X z := c.X_add _ _

lemma cutoff {κ : ℝ} (hr : p.δ/(1-p.δ) ≤ κ)
    {z : c.Space} (hg : c.MeanGeometry d p z) (i j : Fin N) :
    ‖c.T (z-c.y d p) i - c.T (z-c.y d p) j‖ ≤ κ * ‖c.Y d p i - c.Y d p j‖ := by
  have h1 := hg.2.2 j i
  rw [← c.perturb d p z] at h1
  simp only [Pi.add_apply,add_sub_cancel_left] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

end LJ.Exp.Dictionary.Fiber
