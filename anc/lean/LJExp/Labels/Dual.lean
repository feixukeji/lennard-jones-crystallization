import LJExp.Labels.Area

/-! # Predicting the coordinates of every bond

On variations vanishing at the anchors each coordinate of every bond is
a linear functional of the residual, of norm at most two. We construct
its representing vector on the range and include it in the full space.
-/

open scoped Classical
noncomputable section
namespace LJ.Exp.Labels
open LJ LJ.Local

lemma represent {E A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup A] [Module ℝ A]
    (L : A →ₗ[ℝ] E) (f : A →ₗ[ℝ] ℝ) (hf : ∀ a, |f a| ≤ 2*‖L a‖) :
    ∃ u : E, ‖u‖ ≤ 2 ∧ ∀ a, inner ℝ u (L a) = f a := by
  let S := LinearMap.range L
  have sur (v : S) : ∃ a, L a = v.1 := v.2
  choose g hg using sur
  have eq {v : S} {a : A} (h : L a = v.1) : f (g v) = f a := by
    have h1 := hf (g v - a)
    rw [map_sub, map_sub, hg, h, sub_self, norm_zero, mul_zero] at h1
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
  let d : S →ₗ[ℝ] ℝ :=
    { toFun := fun v => f (g v)
      map_add' := fun v w => (eq (v := v+w) (a := g v+g w) (by
        rw [map_add, hg, hg]; rfl)).trans (map_add _ _ _)
      map_smul' := fun c v => (eq (v := c • v) (a := c • g v) (by
        rw [map_smul, hg]; rfl)).trans (map_smul _ _ _) }
  let u := (InnerProductSpace.toDual ℝ S).symm (LinearMap.toContinuousLinearMap d)
  have hu (v : S) : inner ℝ u v = f (g v) := InnerProductSpace.toDual_symm_apply
  refine ⟨u.1, ?_, fun a => ?_⟩
  · have h := hf (g u)
    rw [← hu, real_inner_self_eq_norm_sq, hg] at h
    change |‖u‖^2| ≤ 2*‖u‖ at h
    rw [abs_of_nonneg (sq_nonneg _)] at h
    change ‖u‖ ≤ 2
    nlinarith
  · let v : S := ⟨L a,a,rfl⟩
    exact (hu v).trans (eq (v := v) rfl)

variable {ι : Type} {K : ι → Prop}

def freeSub (K : ι → Prop) : Submodule ℝ (ι → Plane) where
  carrier := {d | Locked K d}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy i hi => by
    rw [Pi.add_apply, show x i = 0 from hx i hi, show y i = 0 from hy i hi, add_zero]
  smul_mem' := fun r x hx i hi => by
    rw [Pi.smul_apply, show x i = 0 from hx i hi, smul_zero]

abbrev Channel (ι : Type) := Flag ι × Fin 2

def coord (f : Flip ι) (j : Channel ι) : (ι → Plane) →ₗ[ℝ] ℝ where
  toFun d := edge f d j.1 j.2
  map_add' d e := by simp only [edge, Pi.add_apply, PiLp.add_apply, PiLp.sub_apply]; ring
  map_smul' r d := by
    simp only [edge, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

variable [Fintype ι]

lemma predictor_exists (g : Mesh K) (j : Channel ι) :
    ∃ u : DefSpace ι, ‖u‖ ≤ 2 ∧ ∀ d, Locked K d →
      inner ℝ u (residual g d) = coord g.f j d := by
  obtain ⟨u,h1,h2⟩ := represent ((residual g).comp (freeSub K).subtype)
    ((coord g.f j).comp (freeSub K).subtype) (fun d => edge_single g d.2 j.1 j.2)
  exact ⟨u,h1,fun d hd => h2 ⟨d,hd⟩⟩

def predictor (g : Mesh K) (j : Channel ι) := (predictor_exists g j).choose

lemma pred_norm (g : Mesh K) (j : Channel ι) : ‖predictor g j‖ ≤ 2 :=
  (predictor_exists g j).choose_spec.1

lemma pred_diff (g : Mesh K) (j : Channel ι) {x y : ι → Plane} (h : ∀ i, K i → y i = x i) :
    inner ℝ (predictor g j) (residual g y) - inner ℝ (predictor g j) (residual g x) =
      coord g.f j y - coord g.f j x := by
  rw [← inner_sub_right, ← map_sub, ← map_sub]
  exact (predictor_exists g j).choose_spec.2 _ fun i hi => by rw [Pi.sub_apply, h i hi, sub_self]

end LJ.Exp.Labels
