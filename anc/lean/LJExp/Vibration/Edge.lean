import LJExp.Vibration.Main
import LJExp.Transport.Restriction

/-! # Inputs for `Transport.bad_edges` and `Transport.log_restriction`

The curvature constant is independent of the positive mass. In particular
the estimates apply with the mass `1/(k+1)` used in the definition of `fB`.
-/

open Set Filter Topology MeasureTheory

namespace LJ.Exp.Vibration

open LJ Transport

variable {m n κ β ℓ tp : ℝ} {χ : ℝ → ℝ}

lemma torusK_integral (m n : ℝ) (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1 / 8)
    (hb : 0 < β) (hl : 0 < ℓ) {h : ℝ} (hh : 0 < h) (M : ℕ) [NeZero M]
    (h₀ : ∀ u, 0 ≤ Kper m n χ κ β ℓ M u) :
    Continuous (torusK m n χ κ β ℓ h (M := M)) ∧
    (Integrable fun u : Tor M → Plane => Real.exp (-torusK m n χ κ β ℓ h u)) ∧
    0 < ∫ u : Tor M → Plane, Real.exp (-torusK m n χ κ β ℓ h u) := by
  have hK := continuous_Kper m n hχ hk hk' hb hl M
  refine ⟨by unfold torusK; fun_prop, ?_⟩
  have e : (fun u : Tor M → Plane => Real.exp (-torusK m n χ κ β ℓ h u)) =
      integrand m n χ κ β ℓ (h ^ 2) M := by
    funext u
    rw [torusK, integrand, neg_add', sub_eq_add_neg]
  rw [e]
  exact integral_finite m n hχ hk hk' hb hl (sq_pos_of_pos hh) M h₀

/-- Jointly uniform hypotheses for the edge tail and the loss of log partition
function on restricting all basis differences. -/
theorem torus_inputs (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η₀ c : ℝ, 0 < κ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧ 0 < c ∧
      ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] {κ β t h : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < β →
        t ∈ Icc (1 - η₀) tp → 0 < h →
          let K := torusK m n χ κ β (ell m n t) h (M := M)
          Continuous K ∧ (Integrable fun u => Real.exp (-K u)) ∧
            (0 < ∫ u, Real.exp (-K u)) ∧ EdgeBound K c := by
  obtain ⟨k₁, e₁, a, _, hk₁, hk', he₁, he', ha, -, h₁⟩ := torus_coercive hn hm hχ htp
  obtain ⟨k₂, e₂, c, _, hk₂, -, he₂, -, hc, -, h₂⟩ := torus_strong hn hm hχ htp
  refine ⟨min k₁ k₂, min e₁ e₂, c / 4, lt_min hk₁ hk₂, lt_min he₁ he₂,
    (min_le_left _ _).trans he', by positivity, ?_⟩
  filter_upwards [h₁, h₂] with M hA hB
  intro inst κ β t h hk hk₀ hb ht hh
  obtain ⟨hk₁', hk₂'⟩ := le_min_iff.mp hk₀
  have ht₁ : t ∈ Icc (1-e₁) tp := ⟨(sub_le_sub_left (min_le_left _ _) _).trans ht.1, ht.2⟩
  have ht₂ : t ∈ Icc (1-e₂) tp := ⟨(sub_le_sub_left (min_le_right _ _) _).trans ht.1, ht.2⟩
  have hl := ell_pos hn hm (show 0 < t by linarith [ht₁.1])
  obtain ⟨hK, hZ, hZ'⟩ := torusK_integral m n hχ hk (hk₁'.trans hk') hb hl hh M
    (fun u => (mul_nonneg ha.le (gradSq_nonneg u)).trans (hA hk hk₁' hb ht₁ u).1)
  exact ⟨hK, hZ, hZ', edge_bound hc (fun u v => (hB hk hk₂' hb ht₂ u v).1)⟩

end LJ.Exp.Vibration
