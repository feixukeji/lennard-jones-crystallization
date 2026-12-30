import LJExp.Vibration.Strong
import LJExp.Vibration.Main
import LJExp.Vibration.Stress.Harmonic
import LJExp.Vibration.Stress.Bond

/-! # Uniform bounds for the compression of the reference torus

Differentiate on the dilation ray `s ↦ s * ℓ` at `s = 1`. The anharmonic
error is arbitrarily small relative to `gradSq`, uniformly in `β > 0`.
-/

open Filter Set
noncomputable section
namespace LJ.Exp.Vibration
open LJ
variable {m n tp : ℝ} {χ : ℝ → ℝ}

def compression (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) {M : ℕ} [NeZero M]
    (u : Tor M → Plane) :=
  -(ℓ * deriv (fun a => Kper m n χ κ β a M u) ℓ)

namespace Stress

theorem torus_deriv {a ε : ℝ} (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ)
    (ha : 0 < a) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ {κ β ℓ : ℝ}, 0 < κ → κ ≤ k → 0 < β → a ≤ ℓ →
      ∀ (M : ℕ) [NeZero M] (u : Tor M → Plane), ∃ E : ℝ,
        HasDerivAt (fun s : ℝ => Kper m n χ κ β (s * ℓ) M u - form m n (s * ℓ) u / 4) E 1 ∧
        |E| ≤ ε * gradSq u := by
  have hw := weightSum_nonneg n
  let e := ε / (weightSum n + 1)
  have he' : 0 < e := by unfold e; positivity
  obtain ⟨k, hk, h⟩ := bond_deriv hn hm hχ ha he'
  refine ⟨k, hk, ?_⟩
  intro κ β ℓ hκ hκ' hb hl M inst u
  choose F hd hF using h hκ hκ' hb hl
  have hs : HasDerivAt (fun s : ℝ => ∑ v ∈ cut M, ∑ i,
        (Wz m n χ κ β (triPoint (s * ℓ) v.1) (diff u v.1 i) -
          Q m n (s * ℓ) v (diff u v.1 i) / 2))
      (∑ v ∈ cut M, ∑ i, F v (diff u v.1 i)) 1 :=
    HasDerivAt.fun_sum fun v _ => HasDerivAt.fun_sum fun i _ => hd v _
  refine ⟨_, (hs.div_const 2).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_), ?_⟩
  · simp only [Kper_eq, form, Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  have hsum := sum_bound hn u (cut M) he'.le (F := F) hF
  have hw' : e * weightSum n ≤ ε := by
    unfold e
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hg := gradSq_nonneg u
  linarith only [hsum, mul_le_mul_of_nonneg_right hw' hg, mul_nonneg he.le hg]

private lemma of_dilation {f : ℝ → ℝ} {ℓ d : ℝ} (hl : 0 < ℓ)
    (h : HasDerivAt (fun s => f (s * ℓ)) d 1) :
    DifferentiableAt ℝ f ℓ ∧ ℓ * deriv f ℓ = d := by
  have hd : HasDerivAt f (d * (1 / ℓ)) ℓ := by
    refine (h.comp_of_eq ℓ ((hasDerivAt_id' ℓ).div_const ℓ)
      (div_self hl.ne').symm).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, div_mul_cancel₀ _ hl.ne']
  exact ⟨hd.differentiableAt, by rw [hd.deriv]; field_simp⟩

end Stress

theorem compression_bounds (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η c C : ℝ, 0 < κ₀ ∧ 0 < η ∧ η ≤ 1/2 ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] {κ β t : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < β →
        t ∈ Icc (1-η) tp → ∀ u : Tor M → Plane,
          let ℓ := ell m n t
          DifferentiableAt ℝ (fun a => Kper m n χ κ β a M u) ℓ ∧
          c * gradSq u ≤ compression m n χ κ β ℓ u ∧
          compression m n χ κ β ℓ u ≤ C * gradSq u := by
  obtain ⟨η, c, C, hη, hη', hc, hC, h⟩ := Stress.harmonic hn hm htp
  have ha := ell_pos hn hm (one_pos.trans htp)
  obtain ⟨k, hk, he⟩ := Stress.torus_deriv hn hm hχ ha (half_pos hc)
  refine ⟨k, η, c / 2, C + c / 2, hk, hη, hη', half_pos hc, by positivity, ?_⟩
  filter_upwards [h] with M hM
  intro inst κ β t hκ hκ' hb ht u ℓ
  have hl := ell_lower hn hm (by linarith [ht.1]) ht.2
  obtain ⟨D, hd, hD, hD'⟩ := hM ht u
  obtain ⟨E, herr, hE⟩ := he hκ hκ' hb hl M u
  have hK : HasDerivAt (fun s : ℝ => Kper m n χ κ β (s * ℓ) M u) (E + -D) 1 :=
    (herr.fun_add hd).congr_of_eventuallyEq (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm)
  obtain ⟨hdiff, hder⟩ := Stress.of_dilation (f := fun a => Kper m n χ κ β a M u)
    (ha.trans_le hl) hK
  refine ⟨hdiff, ?_⟩
  rw [compression, hder]
  obtain ⟨e₁, e₂⟩ := abs_le.mp hE
  constructor <;> linarith only [hD, hD', e₁, e₂]

end LJ.Exp.Vibration
