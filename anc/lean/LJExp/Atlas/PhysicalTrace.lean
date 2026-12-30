import LJExp.Atlas.Modulus

/-! # The physical dual norm of the centred frame forces -/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Gap Vibration
open Labels (Flag Stars Locked)
open LJ.Exp.Euclidean (Vec pack dim potential prob SmoothEnergy)

variable {I J : Type} [Fintype I] [Fintype J] {P K : I → Prop} {y : I → Plane}
  {q n ℓ m κ β t c b R B ε : ℝ} {M : ℕ} (s : Stars P q y)
  {T : (J → Plane) →L[ℝ] (I → Plane)} {χ : ℝ → ℝ}

lemma gradient_scale (u : I → Plane) (r : ℝ) :
    Intrinsic.gradient s (r • u) = r^2 * Intrinsic.gradient s u := by
  rw [Intrinsic.gradient,Intrinsic.gradient,mul_sum]
  exact sum_congr rfl fun z _ => by
    rw [← differenceMap_apply,← differenceMap_apply,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,
      sq_abs]

lemma gradient_hess {F : (J → Plane) → ℝ}
    (ht : 0 < t) (hk : SmoothEnergy (Euclidean.lift (potential F t)))
    (hg : ∀ x w, c * Intrinsic.gradient s (T w) ≤ F (x+w)+F (x-w)-2*F x)
    (x w : Vec (dim J)) : c * Intrinsic.gradient s (pulled T w) ≤
      Euclidean.Couple.Hess (Euclidean.lift (potential F t)) x w := by
  refine Euclidean.potential_hess hk ht (fun u r => ?_) x
  have h := hg ((pack J).symm u) (r • (pack J).symm w)
  rw [map_smul,gradient_scale] at h
  simp only [Euclidean.lift,Function.comp_apply,map_sub,map_add,map_smul,pulled,
    ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe]
  exact le_trans (le_of_eq (by ring)) h

lemma weighted_hess {F : (J → Plane) → ℝ}
    (hn : 2 < n) (hc : 0 < c) (ht : 0 < t) (hk : SmoothEnergy (Euclidean.lift (potential F t)))
    (hg : ∀ x w, c * Intrinsic.gradient s (T w) ≤ F (x+w)+F (x-w)-2*F x)
    (M : ℕ) (x w : Vec (dim J)) :
    ∑ i ∈ edges I M, Vibration.wt n i.2 * ‖obs s (pulled T) i w‖^2 ≤
      weightSum n/c * Euclidean.Couple.Hess (Euclidean.lift (potential F t)) x w := by
  simp only [edges,sum_product,obs_apply]
  refine (Intrinsic.weighted_le hn s (fun _ => cut M) (pulled T w)).trans ?_
  exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left
    (gradient_hess s ht hk hg x w) (div_nonneg (weightSum_nonneg n) hc.le))

def totalWeight (K : I → Prop) (n ℓ : ℝ) (M : ℕ) :=
  ∑ z, ∑ v ∈ cut M, Vibration.wt n v*cost s K ℓ z v

lemma totalWeight_nn (K : I → Prop) (n ℓ : ℝ) (M : ℕ) : 0 ≤ totalWeight s K n ℓ M :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (wt_pos _ _).le (cost_nn ..)

theorem physical_trace {F : (J → Plane) → ℝ}
    (hn : 2 < n) (hc : 0 < c) (ht : 0 < t) (hk : SmoothEnergy (Euclidean.lift (potential F t)))
    (hm : Pinned.Moments (potential F t) b)
    (hg : ∀ x w, c * Intrinsic.gradient s (T w) ≤ F (x+w)+F (x-w)-2*F x)
    {W : Plane → Plane → ℝ} (hf : Forces W n ℓ B) (hB : 0 ≤ B)
    (hT : Function.Injective T) (hR : 0 ≤ R)
    (hd : ∀ w i, ‖pulled T w i‖^2 ≤ R*physicalMetric s (pulled T) w)
    (K : I → Prop) (M : ℕ) (he : 0 < ε) :
    ∃ (U : Vec (dim J) →L[ℝ] ℝ) (Z : Vec (dim J) → ℝ), Integrable Z (prob (potential F t)) ∧
      (∫ x, Z x ∂prob (potential F t)) ≤
        B^2*(weightSum n/c)*(4*R)*totalWeight s K n ℓ M/(2*ε) ∧
      ∀ x v, |responseSum s K (pulled T) M W ℓ x v - U v| ≤
        ε*physicalMetric s (pulled T) v + Z x := by
  let H := pulled T
  let w := fun i : Edge I => Vibration.wt n i.2
  let a := fun i : Edge I => 4*R*cost s K ℓ i.1 i.2
  let ψ := fun i : Edge I => W (triPoint ℓ i.2.1)
  have hn₀ (i) (_ : i ∈ edges I M) : 0 ≤ a i :=
    mul_nonneg (by positivity) (cost_nn ..)
  have hin : Function.Injective H := hT.comp (pack J).symm.injective
  obtain ⟨d,E,hE⟩ := metric_basis s H hin hd
  have hd' (i) (_ : i ∈ edges I M) (v) :
      ‖changeMap s K H i v‖^2 ≤ a i*‖E v‖^2 := by
    rw [hE,changeMap_apply]
    have := cost_nn s K ℓ i.1 i.2
    refine (residual_sq s K ℓ i.1 i.2 (H v)).trans ((mul_le_mul_of_nonneg_left
      (add_le_add (hd v i.1.1) (hd v (target s i.1 i.2))) (by positivity)).trans_eq ?_)
    unfold H a; ring
  obtain ⟨U,Z,hi,hz,hu⟩ := force_trace (t := edges I M) (ψ := ψ) (D := obs s H)
    (w := w) hk (Euclidean.gibbs hm) (fun _ _ => (wt_pos _ _).le) hB
    (fun i _ => hf i.2) (div_nonneg (weightSum_nonneg n) hc.le)
    (weighted_hess s hn hc ht hk hg M) E (changeMap s K H) a hn₀ hd' he
  refine ⟨U,Z,hi,hz.trans_eq ?_,fun x v => (hu x v).trans_eq (by rw [hE])⟩
  have eq : ∑ i ∈ edges I M, w i*a i = 4*R*totalWeight s K n ℓ M := by
    simp only [edges,sum_product,w,a,totalWeight,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq,← mul_assoc]

end LJ.Exp.Atlas
