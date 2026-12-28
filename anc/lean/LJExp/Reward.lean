import LJExp.DefectMeasure
import LJExp.Uniform
import LJExp.Pois

/-!
# A finite square comparison from the DLR equations

The free partition function in a smaller square is compared with a
partition function rewarding defects in the original square. The only
term involving the exterior is the attraction across the boundary.
-/

open MeasureTheory Set Filter
open scoped ENNReal
namespace LJ.Exp
open LJ LJ.Local LJ.LowStatement
open LJ.Low.GB (wL)

variable {m n β μ ℓ R ε θ U L D d : ℝ} {P : Measure Config}

/-- Partition function with a reward `θ` per defective particle. The
Poisson normalization contributes the factor `exp (-L²)`. -/
noncomputable def rewardWeight (m n β μ ℓ R ε θ L : ℝ) (N : ℕ) (x : Fin N → Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-β * (Gen.energy m n x - μ * N) +
    β * θ * (defectCount m n ℓ R ε (Local.square 0 L) (cf x)).toReal))

def RewardBound (m n β μ ℓ R ε θ L U : ℝ) : Prop :=
  poissonInt (Local.square 0 L) (rewardWeight m n β μ ℓ R ε θ L) ≤
    ENNReal.ofReal (Real.exp (U - L ^ 2))

lemma defectCount_ne_top (S : Config) {B : Set Plane} (h : B ⊆ Local.square 0 L) :
    defectCount m n ℓ R ε B S ≠ ⊤ :=
  ne_top_of_le_ne_top (Low.GB.meas_square_ne_top S L)
    (measure_mono (inter_subset_left.trans h))

private lemma reward_exponential (hn : 2 < n) (hm : n < m) (hb : 0 < β)
    (hP : IsGibbs m n β μ P) (hℓ : 0 < ℓ) (hR : 0 < R) (hθ : 0 < θ)
    (hD : ∀ v : Plane, -(D * Low.dcy n v) ≤ Gen.V m n ‖v‖) (hD0 : 0 < D)
    (hd : R * ℓ / Gen.spacing m n < d) (hL : 0 < L)
    (hU : RewardBound m n β μ ℓ R ε θ L U) :
    (∫⁻ S, ENNReal.ofReal (β * θ) * defectCount m n ℓ R ε (innerSq 0 L d) S ∂P) +
      ENNReal.ofReal (Low.lX m n β μ (L - 3) - U) ≤
    (∫⁻ S, ENNReal.ofReal β * Low.GB.attr D n L S ∂P) +
      ENNReal.ofReal (-(Low.lX m n β μ (L - 3) - U)) := by
  have := hP.prob
  have ha := Gen.spacing_pos hn hm
  have hd0 : 0 ≤ d := le_trans (by positivity) hd.le
  have hb0 := (ENNReal.ofReal_pos.mpr hb).ne'
  let a := fun S => ENNReal.ofReal (β * θ) * defectCount m n ℓ R ε (innerSq 0 L d) S
  let b := fun S => ENNReal.ofReal β * Low.GB.attr D n L S
  let c := Low.lX m n β μ (L - 3) - U
  have ham : Measurable a :=
    (measurable_defectCount ha hℓ hR (measurableSet_innerSq 0 L d)).const_mul _
  have hbm : Measurable b := (Low.GB.measurable_attr _ _ _).const_mul _
  have ha' (S) : a S ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (defectCount_ne_top S (innerSq_subset hd0))
  refine mean_le ham hbm ha' (c := c) ?_
  have hf : Measurable (fun S => if b S = ⊤ then 0 else
      ENNReal.ofReal (Real.exp ((a S).toReal - (b S).toReal + c))) :=
    Measurable.ite (hbm (measurableSet_singleton ⊤)) measurable_const
      (Real.measurable_exp.comp ((ham.ennreal_toReal.sub hbm.ennreal_toReal).add_const c)).ennreal_ofReal
  refine Low.GB.dlr_le (toLowGibbs hn hm hb hP) hL hf
    (K := ENNReal.ofReal (Real.exp (U - L ^ 2))) (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    ENNReal.ofReal_ne_top (F := rewardWeight m n β μ ℓ R ε θ L) hU fun S N => ?_
  filter_upwards [Local.ae_injective N] with x hxi hx
  let ξ := S.out (Local.square 0 L)
  have he : (ξ.add x).inn (Local.square 0 L) = cf x := Config.ext' (Config.inn_add hx)
  have hbx : b (ξ.add x) = ENNReal.ofReal β * ∑ i, Low.GB.nbr D n ξ (x i) :=
    congrArg (ENNReal.ofReal β * ·) (Low.GB.attr_add D n S hxi hx)
  by_cases hbt : b (ξ.add x) = ⊤
  · rw [ite_eq_left hbt, mul_zero, mul_zero]; exact zero_le
  rw [ite_eq_right hbt]
  have hs : ∑ i, Low.GB.nbr D n ξ (x i) ≠ ⊤ := by
    intro h
    rw [hbx, h, ENNReal.mul_top hb0] at hbt
    exact hbt rfl
  have ho := Low.GB.outer_ge hD hD0 hs
  have h1 := defect_restrict (ε := ε) (L := L) ha hℓ hR hd (ξ.add x)
  rw [he] at h1
  have h2 := ENNReal.toReal_mono (defectCount_ne_top (cf x) (Subset.refl _)) h1
  have h3 : (a (ξ.add x)).toReal ≤ β * θ *
      (defectCount m n ℓ R ε (Local.square 0 L) (cf x)).toReal := by
    dsimp only [a]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : (b (ξ.add x)).toReal = β * (∑ i, Low.GB.nbr D n ξ (x i)).toReal := by
    rw [hbx, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb.le]
  refine le_trans ?_ (mul_le_mul_left (Low.GB.partOut_lower hn hm hb μ hL.le S) _)
  unfold LowStatement.boltz rewardWeight
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  dsimp only [c, ξ] at *
  linarith [mul_le_mul_of_nonneg_left ho hb.le]

/-- A uniform comparison at any size `L`, without taking a thermodynamic
limit or assuming the existence of an entropy density. -/
theorem defect_square (hn : 2 < n) (hm : n < m) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {β μ ℓ R ε θ L d U : ℝ} {P : Measure Config},
      1 ≤ β → |μ| ≤ M → IsGibbs m n β μ P → 0 < ℓ → 0 < R → 0 < θ →
      R * ℓ / Gen.spacing m n < d → 2 * d ≤ L →
      RewardBound m n β μ ℓ R ε θ L U →
      β * θ * ((defectDensity m n ℓ R ε P).toReal * (L - 2 * d) ^ 2) +
        Low.lX m n β μ (L - 3) ≤ U + β * (K * (wL n L * L ^ 2 + 4 * (L * √L))) := by
  obtain ⟨D, hD0, hD⟩ := Low.GB.V_ge hn hm
  obtain ⟨K, hK, hA⟩ := uniform_attraction hn hm hM hD0
  refine ⟨K, hK, ?_⟩
  intro β μ ℓ R ε θ L d U P hb hμ hP hℓ hR hθ hd hL hU
  have hb' : 0 < β := by linarith
  have ha := Gen.spacing_pos hn hm
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd.le
  have hL0 : 0 < L := by linarith
  have hs := gibbsStationary _ _ _ _ hn hm hb' P hP
  have hρ := Low.GB.density_ne_top hn hm (toLowGibbs hn hm hb' hP) hs hb'
  have ht := ne_top_of_le_ne_top hρ (defect_le_density m n ℓ R ε P)
  have h := reward_exponential hn hm hb' hP hℓ hR hθ hD hD0 hd hL0 hU
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    defectCount_mean ha hℓ hR hs hρ (measurableSet_innerSq 0 L d), innerSq,
    volume_square _ (by linarith : 0 ≤ L - 2 * d)] at h
  have h1 := h.trans (add_le_add_left (mul_le_mul_right (hA β μ P hb hμ hP L hL0.le) _) _)
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  have hw := Low.GB.wL_pos n L
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at h2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_pos hb' hθ).le,
    ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hb'.le,
    ENNReal.toReal_ofReal (show 0 ≤ K * (wL n L * L ^ 2 + 4 * (L * √L)) by positivity),
    ENNReal.toReal_ofReal'] at h2
  rcases le_total (Low.lX m n β μ (L - 3)) U with h3 | h3
  · rw [max_eq_right (by linarith : Low.lX m n β μ (L - 3) - U ≤ 0),
      max_eq_left (by linarith : 0 ≤ -(Low.lX m n β μ (L - 3) - U))] at h2
    linarith
  · rw [max_eq_left (by linarith : 0 ≤ Low.lX m n β μ (L - 3) - U),
      max_eq_right (by linarith : -(Low.lX m n β μ (L - 3) - U) ≤ 0)] at h2
    linarith

end LJ.Exp
