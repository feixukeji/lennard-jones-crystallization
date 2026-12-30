import LJExp.Atlas.PhysicalTrace

/-! # Integration of the error under the intrinsic law -/

open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Gap Vibration
open Labels (Flag Stars)
open LJ.Exp.Euclidean (Vec pack dim potential prob SmoothEnergy massive)

variable {I J : Type} [Fintype I] [Fintype J] {P K : I → Prop} {y : I → Plane}
  {q n ℓ t c b R B D ε : ℝ} {M : ℕ} (s : Stars P q y)
  {T : (J → Plane) →L[ℝ] (I → Plane)} {F : (J → Plane) → ℝ}

lemma measured (ht : 0 < t) (hc : 0 < c) (hf : Continuous F) (hp : ∀ x, 0 ≤ F x)
    (hm : Pinned.Moments (potential F t) b) (hk : SmoothEnergy (Euclidean.lift (potential F t)))
    (hg : ∀ x w, c*Intrinsic.gradient s (T w) ≤ F (x+w)+F (x-w)-2*F x)
    (hR : 0 < R) (hd : ∀ w i, ‖T w i‖^2 ≤ R*Intrinsic.gradient s (T w)) (i : I) :
    Mean (prob (potential F t)) (fun x => ‖pulled T x i‖^2) (Deformation.variance c R) := by
  let G := (ContinuousLinearMap.proj i : (I → Plane) →L[ℝ] Plane).comp T
  have h₀ (x w) : ‖G (x-w)‖^2 ≤ 4*R/c *
      (massive F t x+massive F t w-2*massive F t ((2:ℝ)⁻¹ • (x+w))) := by
    let u := (2:ℝ)⁻¹ • (x+w)
    let v := (2:ℝ)⁻¹ • (x-w)
    have e := Euclidean.massive_second F t u v
    have h := hg u v
    rw [show u+v=x by unfold u v; module,show u-v=w by unfold u v; module] at e h
    have h₁ := mul_nonneg ht.le (Euclidean.squares_nn v)
    have h₂ : c*Intrinsic.gradient s (T v) ≤
        massive F t x+massive F t w-2*massive F t u := by linarith only [e,h,h₁]
    unfold v at h₂
    rw [map_smul,gradient_scale] at h₂
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    change ‖T (x-w) i‖^2*c ≤ 4*R*(massive F t x+massive F t w-2*massive F t u)
    linarith only [mul_le_mul_of_nonneg_left h₂ hR.le,
      mul_le_mul_of_nonneg_left (hd (x-w) i) hc.le]
  have he := (Euclidean.best_min hf hp ht).observation (Euclidean.massive_cont hf t) ht
    (Euclidean.massive_ge hp t) (by positivity : 0 < 4*R/c) G h₀
  constructor
  · have h₂ := Euclidean.gibbs_second hk (Euclidean.gibbs hm)
    let L := G.comp (pack J).symm.toContinuousLinearMap
    have hl : MemLp L 2 (prob (potential F t)) := (h₂.norm.const_mul ‖L‖).mono'
      L.continuous.aestronglyMeasurable (.of_forall fun x => L.le_opNorm x)
    exact hl.norm.integrable_sq
  rw [Euclidean.unpack_integral hm]
  simp only [pulled,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  exact (div_le_iff₀ hm.pos).mpr he.le

lemma first_cont {W : Plane → Plane → ℝ} {L : Response} {A : ℝ}
    (hl : 0 < ℓ) (hx : Expansion W n ℓ A L) (h : Forces W n ℓ B) (M : ℕ) :
    Continuous (first s W ℓ L M) := by
  unfold first
  refine continuous_const.mul (continuous_finsetSum _ fun z _ => continuous_finsetSum _ fun v _ => ?_)
  have hc := (view s z).continuous.prodMk (view s (move s v.1 z)).continuous
  simpa only [Function.comp_def,Function.uncurry,view_eq] using!
    (work_cont s hx hl h z v).comp hc

def missWeight [DecidableEq I] (K : I → Prop) (y : I → Plane) (n : ℝ) :=
  ∑ i, ∑ j ∈ univ.erase i, missing n 200 (pinsOf K) y i j

lemma miss_le [DecidableEq I] {C : ℝ} (K : I → Prop)
    (h : ∑ i, ∑ j ∈ @Finset.erase I (fun a b => Classical.propDecidable (a=b)) univ i,
      missing n 200 (pinsOf K) y i j ≤ C) :
    missWeight K y n ≤ C := by
  have e : (fun a b : I => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  rw [e] at h
  exact h

lemma expense_mean [DecidableEq I] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → I → Plane} (hD : 0 < D) (he : 0 < ε) (hl : 0 < ℓ)
    (hm : ∀ i, Mean μ (fun x => ‖U x i‖^2) R) (K : I → Prop) (n : ℝ) (M : ℕ) :
    Mean μ (fun x => expense s K n ℓ D ε M (U x))
      ((price D ε ℓ/12 * totalWeight s K n ℓ M + (D+D^2/ε)*missWeight K y n)*(2*R)) := by
  have hi (i j : I) := (hm i).add (hm j)
  have hp := unitCost_pos hD he
  have h₁ := (Mean.sum univ (fun z : Flag I => Mean.sum (cut M) (fun v =>
    (hi z.1 (target s z v)).mul
      (mul_nonneg (wt_pos n v).le (cost_nn s K ℓ z v))))).mul
      (by unfold price; positivity : 0 ≤ price D ε ℓ/12)
  have h₂ := (Mean.sum univ (fun i => Mean.sum (univ.erase i) (fun j =>
    (hi i j).mul (missing_nn n 200 (pinsOf K) y i j)))).mul
      (by positivity : 0 ≤ D+D^2/ε)
  refine (h₁.add h₂).mono (le_of_eq ?_)
  simp only [totalWeight,missWeight,← sum_mul]
  ring

lemma weighted_pairs [DecidableEq I] (K : I → Prop)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hn : 2 < n) :
    ∃ C : ℝ, 0 < C ∧ missWeight K y n ≤ C*Labels.kCount K := by
  obtain ⟨C,hC,h⟩ := missing_sum hn (by norm_num : (1:ℝ) ≤ 200)
  refine ⟨C,hC,miss_le K ?_⟩
  have eq : (pinsOf K).card = Labels.kCount K := by rw [Labels.kCount,Fintype.card_subtype]; rfl
  rw [← eq]
  exact h _ _ hs

end LJ.Exp.Atlas
