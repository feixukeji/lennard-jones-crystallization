import LJExp.Atlas.Pressure.Trace

/-! # Summing over all scales and passing to infinite mass -/

open Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration LJ.Exp.Euclidean

variable {A C δ a b k : ℝ} {M : ℕ} [NeZero M]

def scaleCost (A C δ : ℝ) := 4*A + C*(2+1/δ)
def pressureCost (A C δ : ℝ) := coverCost*countCost*scaleCost A C δ/6

lemma scaleCost_pos (hA : 0 < A) (hC : 0 < C) (hd : 0 < δ) : 0 < scaleCost A C δ := by
  unfold scaleCost; positivity

lemma pressureCost_pos (hA : 0 < A) (hC : 0 < C) (hd : 0 < δ) : 0 < pressureCost A C δ := by
  have := scaleCost_pos hA hC hd
  have := coverCost_pos
  have := countCost_pos
  unfold pressureCost; positivity

lemma charge_integral (hA : 0 < A) (hC : 0 < C) (hd : 0 < δ)
    (ha : 0 < a) (hab : a ≤ b) (j : ℕ) :
    IntervalIntegrable (charge A C δ j) volume a b ∧
    (∫ t in a..b, charge A C δ j t) ≤ scaleCost A C δ := by
  have he := profile_int (by norm_num : (0:ℝ) < 1/2) ha hab
  have hf := profile_integral (by norm_num : (0:ℝ) < 1/2) ha hab
  obtain ⟨hi,hh⟩ := rescaled_int hd ha hab (by positivity : 0 < ((2:ℝ)^j)^2)
  refine ⟨(he.const_mul A).add (hi.const_mul C),?_⟩
  unfold charge
  rw [intervalIntegral.integral_add (he.const_mul A) (hi.const_mul C),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hh hC.le)
  exact (mul_le_mul_of_nonneg_left hf hA.le).trans_eq (by ring)

lemma integrate_sum (hA : 0 < A) (hC : 0 < C) (hd : 0 < δ) (hk : 0 ≤ k)
    (ha : 0 < a) (hab : a ≤ b) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (h : ∀ t, a ≤ t → 6*f t ≤ coverCost*k *
      ∑ j ∈ range (depthCount M), charge A C δ j t) :
    (∫ t in a..b, f t) ≤ pressureCost A C δ * k * Pinned.H M := by
  let s := range (depthCount M)
  have hi (j : ℕ) (_ : j ∈ s) := (charge_integral hA hC hd ha hab j).1
  have hg : IntervalIntegrable (fun t => ∑ j ∈ s, charge A C δ j t) volume a b := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum s hi
  have h₁ := intervalIntegral.integral_mono_on hab (hf.const_mul 6) (hg.const_mul (coverCost*k))
    (fun t ht => h t ht.1)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum hi] at h₁
  have h₂ := sum_le_sum (s := s) fun j _ => (charge_integral hA hC hd ha hab j).2
  rw [sum_const,nsmul_eq_mul,show s.card = depthCount M from card_range _] at h₂
  have hc := coverCost_pos
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right (count_depth M).2.2 (scaleCost_pos hA hC hd).le)
  have h₄ := h₁.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  unfold pressureCost
  linarith only [h₄]

variable {J : Type} [Fintype J] {F : (J → Plane) → ℝ} {H : (Tor M → Plane) → ℝ}
  {C₁ C₂ : ℝ}

theorem sum_pressure (hA : 0 < A) (hC : 0 < C) (hd : 0 < δ) (hk : 0 ≤ k)
    (hF : Continuous F) (hH : Continuous H) (hc₁ : 0 < C₁) (hc₂ : 0 < C₂)
    (nf : ∀ x, 0 ≤ F x ∧ F x ≤ C₁*squares x) (nh : ∀ x, 0 ≤ H x ∧ H x ≤ C₂*squares x)
    (gf : ∀ x y, 0 ≤ F (x+y)+F (x-y)-2*F x)
    (gh : ∀ x y, 0 ≤ H (x+y)+H (x-y)-2*H x)
    (h : ∀ t, mass M/2 ≤ t →
      6*(Euclidean.trace F t - Fintype.card J/(M:ℝ)^2*Euclidean.trace H t) ≤
        coverCost*k * ∑ j ∈ range (depthCount M), charge A C δ j t) :
    value F (mass M/2) ≤ Fintype.card J * (value H (mass M/2)/(M:ℝ)^2) +
      pressureCost A C δ * k * Pinned.H M := by
  let ρ := Fintype.card J/(M:ℝ)^2
  have hr : ρ*Fintype.card (Tor M) = Fintype.card J := by
    have hm := NeZero.pos M
    simp only [Tor,Fintype.card_prod,ZMod.card,Nat.cast_mul,ρ]
    field_simp
  have hs := half_pos (mass_pos M)
  have hf := fun x => (nf x).1
  have hh := fun x => (nh x).1
  have ht := mass_identity hF hf (fun x => (nf x).2) hc₁.le gf hH hh
    (fun x => (nh x).2) hc₂.le gh hs ρ hr
  have e : value F (mass M/2) - ρ*value H (mass M/2) ≤ pressureCost A C δ * k * Pinned.H M := by
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop (mass M/2)] with b hb
    have hb' := hs.trans_le hb
    exact integrate_sum hA hC hd hk hs hb (((value_supports hF hf gf).integrable hs hb').sub
      (((value_supports hH hh gh).integrable hs hb').const_mul ρ)) h
  unfold ρ at e
  rw [div_mul_eq_mul_div,mul_div_assoc] at e
  exact sub_le_iff_le_add'.mp e

end LJ.Exp.Atlas.Pressure
