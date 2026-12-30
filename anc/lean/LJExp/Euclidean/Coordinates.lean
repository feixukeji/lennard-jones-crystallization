import LJExp.Euclidean.External
import LJExp.Deformation.Observation

/-! # Product displacements and Euclidean coordinates

The field indices need only form a finite type. In particular the same
identification applies to a free set and to the reference torus.
-/

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace LJ.Exp.Euclidean
open LJ Pinned

variable {I : Type} [Fintype I]

abbrev dim (I : Type) [Fintype I] := Fintype.card I * 2

def address (I : Type) [Fintype I] : I × Fin 2 ≃ Fin (dim I) :=
  (Equiv.prodCongr (Fintype.equivFin I) (Equiv.refl _)).trans finProdFinEquiv

def pack (I : Type) [Fintype I] : (I → Plane) ≃L[ℝ] Vec (dim I) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 fun j =>
        x ((address I).symm j).1 ((address I).symm j).2
      invFun := fun y i => WithLp.toLp 2 fun k => y (address I (i,k))
      left_inv := by intro x; ext i k; simp
      right_inv := by
        intro y
        ext j
        change y (address I ((address I).symm j)) = y j
        rw [Equiv.apply_symm_apply]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma pack_apply (x : I → Plane) (i : I) (j : Fin 2) : pack I x (address I (i,j)) = x i j := by
  change x ((address I).symm (address I (i,j))).1 ((address I).symm (address I (i,j))).2 = _
  rw [Equiv.symm_apply_apply]

lemma pack_inner (x y : I → Plane) : ⟪pack I x,pack I y⟫ = ∑ i, ⟪x i,y i⟫ := by
  rw [PiLp.inner_apply,← Equiv.sum_comp (address I),Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => by simp only [PiLp.inner_apply,pack_apply]

lemma pack_sq (x : I → Plane) : ‖pack I x‖^2 = ∑ i, ‖x i‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using pack_inner x x

lemma unpack_sq (x : Vec (dim I)) : ∑ i, ‖(pack I).symm x i‖^2 = ‖x‖^2 := by
  rw [← pack_sq,ContinuousLinearEquiv.apply_symm_apply]

private def cube (n : ℕ) : Set (Vec n) := {x | ∀ j, x j ∈ Icc (0:ℝ) 1}

private lemma cube_meas (n : ℕ) : MeasurableSet (cube n) := by
  simp only [cube,ofPred_forall]
  exact MeasurableSet.iInter fun j =>
    (show Measurable (fun x : Vec n => x j) by fun_prop) measurableSet_Icc

private lemma cube_volume (n : ℕ) : volume (cube n) = 1 := by
  let S : Set (Fin n → ℝ) := univ.pi fun _ => Icc 0 1
  have e : cube n = WithLp.ofLp ⁻¹' S := by
    ext x
    simp only [cube,S,mem_ofPred_eq,mem_preimage,Set.mem_pi,mem_univ,true_implies]
  have ms : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have p := PiLp.volume_preserving_ofLp (Fin n)
  rw [e,← Measure.map_apply p.measurable ms,p.map_eq,volume_pi,Measure.pi_pi]
  simp [Real.volume_Icc]

lemma pack_volume (I : Type) [Fintype I] : MeasurePreserving (pack I) volume volume := by
  let f := pack I
  have a : f ⁻¹' cube (dim I) = univ.pi (fun _ => cube 2) := by
    ext x
    change (∀ j, (f x) j ∈ Icc (0:ℝ) 1) ↔ _
    rw [Set.mem_pi]
    constructor
    · intro h i _ k
      simpa only [f,pack_apply] using h (address I (i,k))
    · intro h j
      exact h ((address I).symm j).1 (mem_univ _) ((address I).symm j).2
  let μ := (volume : Measure (I → Plane)).map f
  have : μ.IsAddHaarMeasure := f.isAddHaarMeasure_map volume
  have v : μ (cube (dim I)) = 1 := by
    unfold μ
    rw [Measure.map_apply f.continuous.measurable (cube_meas _),a,volume_pi,Measure.pi_pi]
    simp [show volume (cube 2) = 1 from cube_volume 2]
  have e := Measure.isAddLeftInvariant_eq_smul μ volume
  have q := congrArg (fun ν : Measure (Vec (dim I)) => ν (cube (dim I))) e
  simp only [v,Measure.smul_apply,cube_volume] at q
  let c := Measure.addHaarScalarFactor μ volume
  have w : (1:ℝ≥0∞) = c := by simpa [c,smul_eq_mul] using q
  refine ⟨f.continuous.measurable,e.trans ?_⟩
  change (c:ℝ≥0∞) • (volume : Measure (Vec (dim I))) = volume
  rw [← w,one_smul]

def lift (K : (I → Plane) → ℝ) : Vec (dim I) → ℝ := K ∘ (pack I).symm

def prob (K : (I → Plane) → ℝ) :=
  volume.withDensity fun x => ENNReal.ofReal (Real.exp (-lift K x) / part K)

lemma pack_emb (I : Type) [Fintype I] : MeasurableEmbedding (pack I) :=
  (pack I).continuous.measurable.measurableEmbedding (pack I).injective

lemma volume_part (K : (I → Plane) → ℝ) :
    (∫ x, Real.exp (-lift K x)) = part K := by
  have h := (pack_volume I).integral_comp (pack_emb I)
    (fun x => Real.exp (-lift K x))
  simpa only [lift,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,part] using h.symm

lemma gibbs {K : (I → Plane) → ℝ} {B : ℝ} (h : Moments K B) :
    Boltzmann (lift K) (prob K) := by
  have he := (pack_volume I).integrable_comp_emb (pack_emb I)
    (g := fun x => Real.exp (-lift K x))
  have hi : Integrable (fun x => Real.exp (-lift K x)) := he.mp (by
    simpa only [lift,Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using h.int)
  refine ⟨⟨?_⟩,part K,h.pos,rfl⟩
  rw [prob,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
      (.of_forall fun x => div_nonneg (Real.exp_pos _).le h.pos.le),
    integral_div,volume_part,div_self h.pos.ne',ENNReal.ofReal_one]

lemma unpack_integral {K : (I → Plane) → ℝ} {B : ℝ} (h : Moments K B)
    (f : Vec (dim I) → ℝ) :
    (∫ x, f x ∂prob K) = (∫ x, f (pack I x) ∂Pinned.density K) / part K := by
  have hm : Measurable (fun x => Real.exp (-lift K x) / part K) :=
    (h.cont.comp (pack I).symm.continuous).neg.rexp.measurable.div_const _
  have hp := h.pos
  have hm' : Measurable (fun x => ENNReal.ofReal (Real.exp (-K x))) :=
    h.cont.neg.rexp.measurable.ennreal_ofReal
  rw [prob,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top),
    Pinned.density,integral_withDensity_eq_integral_toReal_smul hm'
      (.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← (pack_volume I).integral_comp (pack_emb I),
    ← integral_div]
  exact integral_congr_ae (.of_forall fun x => by
    simp only [lift,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,
      ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hp.le),
      ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,div_mul_eq_mul_div])

end LJ.Exp.Euclidean
