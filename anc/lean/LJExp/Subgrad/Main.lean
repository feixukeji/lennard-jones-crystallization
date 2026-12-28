import LJExp.Subgrad.Square
import LJExp.AllStates

/-!
# The joint pressure subgradient (§11.6, equation `eq:subgrad`)

The Gibbs law at `(β, μ)` gives the supporting plane of `β p` in the variables
`(β, β μ)`, with coefficients `(-𝒰, ρ)`.
-/

open MeasureTheory Filter Topology

namespace LJ.Exp

open LJ LJ.Local LJ.Low LJ.LowStatement

variable {m n β μ β' : ℝ} {P : Measure Config}

/-- A fixed erosion of a large square does not change the limiting log partition
function per unit area of the original square. -/
lemma Subgrad.pressure_shift (hn : 2 < n) (hm : n < m) (hb : 0 < β) (μ a : ℝ) :
    Tendsto (fun L : ℝ => lX m n β μ (L - a) / L ^ 2) atTop (𝓝 (β * pressure m n β μ)) := by
  have hs : Tendsto (fun L : ℝ => L - a) atTop atTop :=
    tendsto_atTop_add_const_right _ (-a) tendsto_id
  have hr : Tendsto (fun L : ℝ => (L - a) / L) atTop (𝓝 1) := by
    have h : Tendsto (fun L : ℝ => 1 - a * L⁻¹) atTop (𝓝 (1 - a * 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul a)
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    field_simp
  have h := (((GB.lX_rate hn hm hb μ).comp hs).const_mul β).mul (hr.pow 2)
  rw [one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop a] with L hL ha
  have : 0 < L - a := sub_pos.mpr ha
  simp only [Function.comp_apply]
  field_simp

/-- Equation `eq:subgrad`: the energy and density of any Gibbs state give a joint
subgradient, with no restriction on the comparison parameters except `0 < β'`. -/
theorem subgrad (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hP : IsGibbs m n β μ P)
    (hb' : 0 < β') (μ' : ℝ) :
    β * pressure m n β μ - (β' - β) * energyDensity m n P +
      (β' * μ' - β * μ) * (density P).toReal ≤ β' * pressure m n β' μ' := by
  have hs := gibbsStationary m n β μ hn hm hb P hP
  have hG := toLowGibbs hn hm hb hP
  obtain ⟨K, -, hK⟩ := Subgrad.square_bound hn hm hb hP hG hs hb' μ'
  let c := (β - β') * energyDensity m n P + (β' * μ' - β * μ) * (density P).toReal
  have h₁ := (Subgrad.pressure_shift hn hm hb μ 3).add_const c
  have h₂ := (Subgrad.pressure_shift hn hm hb' μ' 0).add ((GB.attr_rate hn).const_mul K)
  simp only [sub_zero, mul_zero, add_zero] at h₂
  have e : β * pressure m n β μ - (β' - β) * energyDensity m n P +
      (β' * μ' - β * μ) * (density P).toReal = β * pressure m n β μ + c := by
    unfold c; ring
  rw [e]
  refine le_of_tendsto_of_tendsto h₁ h₂ ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have h := div_le_div_of_nonneg_right (hK L hL) (sq_nonneg L)
  rw [add_div, mul_div_cancel_right₀ _ (show L ^ 2 ≠ 0 by positivity), add_div, mul_div_assoc] at h
  exact h

end LJ.Exp
