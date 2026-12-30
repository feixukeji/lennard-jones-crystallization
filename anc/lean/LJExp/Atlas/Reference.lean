import LJExp.Atlas.Area

/-! # The coefficient of the signed area is independent of the class -/

open Finset Set Filter MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Dictionary Deformation Gap Pinned Comparison
open Labels (Stars)
open LJ.Exp.Vibration (compression weightSum weightSum_nonneg)

variable {N M j : ℕ} {d : Box} {p : Geometry} {f : Fiber N} {z : f.Space}
  {m n κ β t tp R A B b c : ℝ} {χ : ℝ → ℝ}

def pressure (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (j : ℕ) [NeZero j] :=
  Pinned.average (Vibration.energy m n χ κ β ℓ j) (compression m n χ κ β ℓ)/(j:ℝ)^2

def referenceCost (A B a n b c : ℝ) :=
  2*c + 2000*(16*A*a+8*B)*weightSum n*b

lemma reference_cost_pos (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) (hc : 0 < c)
    {a : ℝ} (ha : 0 < a) (n : ℝ) : 0 < referenceCost A B a n b c := by
  have := weightSum_nonneg n
  unfold referenceCost; positivity

lemma signed_stress [NeZero j] {L : Response}
    (h : Regime d) (hf : f.Facts d p) (hz : z ∈ f.sites d p) (e : Fin M ≃ f.Survivors d p z)
    {P : Fin M → Prop} (s : Stars P p.q (coordinates e)) (hp : ∀ i, ¬anchors e i → ¬P i)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hb' : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : Expansion (Wz d.m d.n χ κ d.β) d.n d.ℓ A L)
    (h₂ : Forces (Wz d.m d.n χ κ d.β) d.n d.ℓ B)
    (hm : Moments (Vibration.energy d.m d.n χ κ d.β d.ℓ j) (b * H j))
    (hi : Integrable (compression d.m d.n χ κ d.β d.ℓ)
      (density (Vibration.energy d.m d.n χ κ d.β d.ℓ j)))
    (h₃ : pressure d.m d.n χ κ d.β d.ℓ j ∈ Icc 0 c) :
    prediction s d.m d.n χ κ d.β d.ℓ L j ≤
      pressure d.m d.n χ κ d.β d.ℓ j / 2 * (keptArea f d p z - f.l) +
      referenceCost A B d.a d.n b c * strainCost f d p * H j := by
  have h₄ := (abs_le.mp (expected_stress s hp h.spacing h.hn ha hb h₁ h₂ hm hi).2).2
  let S := strainCost f d p
  have hS : 0 ≤ S := add_nonneg (Nat.cast_nonneg _) (Labels.strain_nonneg _ _)
  let σ := pressure d.m d.n χ κ d.β d.ℓ j
  have hσ : 0 ≤ σ := h₃.1
  have h₅ := mul_le_mul_of_nonneg_left (signed_dilation h hf hz e s hp) hσ
  have h₆ : σ*S ≤ c*S*H j := (mul_le_mul_of_nonneg_right h₃.2 hS).trans
    (le_mul_of_one_le_right (mul_nonneg hc hS) (H_one j))
  have h₇ : budget (anchors e) p.q (coordinates e) ≤ 20000*S := by
    unfold budget S
    linarith only [kept_strain hf hz e,Nat.cast_le (α := ℝ) |>.mpr (counts hz e).1]
  have h₈ : d.ℓ ≤ d.a := ell_le h.hn h.hm h.ht.le
  have hw := weightSum_nonneg d.n
  have hh := zero_le_one.trans (H_one j)
  have := h.ground
  have h₉ : (16*A*d.ℓ+8*B)*budget (anchors e) p.q (coordinates e)*weightSum d.n*(b*H j)/12 ≤
      (16*A*d.a+8*B)*(20000*S)*weightSum d.n*(b*H j)/12 := by
    have := budget_nn (anchors e) p.q (coordinates e)
    gcongr
  change prediction s d.m d.n χ κ d.β d.ℓ L j - σ*(dilation s/6) ≤ _ at h₄
  change _ ≤ σ/2*_ + referenceCost A B d.a d.n b c * S * H j
  unfold referenceCost
  unfold S at *
  have h₁₀ : 0 ≤ (16*A*d.a+8*B)*weightSum d.n*b*strainCost f d p*H j := by positivity
  linarith only [h₄,h₅,h₆,h₉,h₁₀]

theorem reference_laws (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k b c : ℝ, 0 < k ∧ 0 < b ∧ 0 < c ∧
      ∀ᶠ j : ℕ in atTop, ∀ [NeZero j] {κ β t : ℝ}, 0 < κ → κ ≤ k → 0 < β →
      t ∈ Icc 1 tp →
      let ℓ := ell m n t
      let T := Vibration.energy m n χ κ β ℓ j
      Moments T (b*H j) ∧ Integrable (compression m n χ κ β ℓ) (density T) ∧
      pressure m n χ κ β ℓ j ∈ Icc 0 c := by
  obtain ⟨k₁,η₁,c,hk₁,he₁,_,hc,h₁⟩ := Vibration.torus_response hn hm hχ htp
  obtain ⟨k₂,η₂,b,_,hk₂,hk₈,he₂,_,hb,_,h₂⟩ := Vibration.torus_strong hn hm hχ htp
  obtain ⟨k₃,η₃,_,_,hk₃,_,he₃,_,hb',_,h₃⟩ := Vibration.torus_coercive hn hm hχ htp
  refine ⟨min k₁ (min k₂ k₃),factor b,c,by positivity,factor_pos hb,hc,?_⟩
  filter_upwards [h₁,h₂,h₃] with j h₁ h₂ h₃
  intro inst κ β t hk hk' hβ ht ℓ T
  simp only [le_min_iff] at hk'
  have hr {η : ℝ} (he : 0 < η) : t ∈ Icc (1-η) tp := ⟨by linarith [ht.1],ht.2⟩
  obtain ⟨hi,_,eq,hu⟩ := h₁ hk hk'.1 hβ (hr he₁)
  rw [eq] at hu
  refine ⟨?_,hi,hu⟩
  rw [← moment_eq]
  exact torus_moments hb (fun x w => (h₂ hk hk'.2.1 hβ (hr he₂) x w).1)
    (Vibration.continuous_Kper m n hχ hk (hk'.2.1.trans hk₈) hβ
      (ell_pos hn hm (one_pos.trans_le ht.1)) j)
    (fun x => (mul_nonneg hb'.le (Vibration.gradSq_nonneg x)).trans (h₃ hk hk'.2.2 hβ (hr he₃) x).1)

end LJ.Exp.Atlas
