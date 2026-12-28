import LJExp.Pinned.Labels

/-! # Finite labelled subsets of the exact lattice

Use a torus of period `100*(j+1)`. The error in `fBeta` is recorded separately
so that the auxiliary period can be chosen after the size of the piece.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Pinned
open LJ Vibration

variable {m n κ β tp : ℝ} {χ : ℝ → ℝ}

abbrev period (j : ℕ) := 100 * (j+1)

instance (j : ℕ) : NeZero (period j) := by unfold period; infer_instance

lemma side_eq (j) : side j = (period j : ℝ) := rfl

private lemma simplify_cost {l k X f C D q : ℝ} (hl : 0 ≤ l) (hk : 0 ≤ k)
    (hC : 0 < C) (hD : 0 < D) (j : ℕ)
    (hX : X ≤ 4 * k) (hcard : l ≤ side j ^ 2)
    (h : |q-f| ≤ D * rate j) :
    l*q + C * (X + l / side j ^ 2) * H (period j) ≤
      l*f + (4*C+D) * ((k+1)*H (period j) + l * rate j) := by
  have hs := side_pos j
  have hH := zero_le_one.trans (H_one (period j))
  have h₁ := (div_le_one (by positivity : 0 < side j ^ 2)).mpr hcard
  have h₂ := mul_le_mul_of_nonneg_right
    (show X + l / side j ^ 2 ≤ 4 * (k+1) by linarith) (mul_pos hC (zero_lt_one.trans_le
      (H_one (period j)))).le
  have hr := Vibration.rate_pos j
  linarith only [h₂,mul_le_mul_of_nonneg_left (abs_le.mp h).2 hl,
    show 0 ≤ D * ((k+1)*H (period j)) by positivity,show 0 ≤ C * l * rate j by positivity]

/-- Estimate with explicit auxiliary index `j`. All pinned sites are counted
among the `N` occupied sites. The number of unoccupied sites does not occur. -/
theorem finite_upper (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η₀ C : ℝ, 0 < κ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1/2 ∧ 0 < C ∧ ∃ R : ℕ, 4 ≤ R ∧
      ∀ᶠ j : ℕ in atTop, ∀ {κ β t : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < β → t ∈ Icc (1-η₀) tp →
      ∀ {I : Type} [Fintype I] {N : ℕ} {z : Fin N → Low.Site}, Function.Injective z →
      fits (period j) z → ∀ (e : I ↪ Fin N), Fintype.card I < N → filled R z e →
      ∀ T : (I → Plane) →L[ℝ] (Fin N → Plane), (∀ x i, T x (e i) = x i) →
      (∀ x i, i ∉ Set.range e → T x i = 0) →
      ∀ (Y : Fin N → Plane) (U : Plane ≃ₗᵢ[ℝ] Plane),
        (∀ i k, Y i - Y k = U (triPoint (ell m n t) (z i - z k))) →
        ∃ B : (I → Plane) →L[ℝ] ℝ,
          let l : ℝ := Fintype.card I
          (∫⁻ v, ee (-(Comparison.vibrationEnergy m n χ κ β Y (T v) + B v))) ≤
            ee (l * fBeta m n χ κ β (ell m n t) +
              C * (((N:ℝ)-l+1)*H (period j) + l * rate j)) := by
  obtain ⟨k₁,e₁,C,hk₁,he₁,he₁',hC,R,hR,hcut⟩ := uniform_cut hn hm hχ htp
  obtain ⟨k₂,e₂,D,hk₂,he₂,-,hD,b,hlim⟩ := fB_limit hn hm hχ htp
  refine ⟨min k₁ k₂,min e₁ e₂,4*C+D,lt_min hk₁ hk₂,lt_min he₁ he₂,
    (min_le_left _ _).trans he₁',by positivity,R,hR,?_⟩
  filter_upwards [period_tendsto.eventually hcut,eventually_ge_atTop b] with j hcut' hj
  intro κ β t hk hk' hb ht I inst N z hz hfit e hN hfill T hT h₀ Y U hY
  let M := period j
  let nz : NeZero M := inferInstanceAs (NeZero (period j))
  let P := active M z e
  let Q := occupied M z
  let dec : DecidablePred P := fun i => Classical.propDecidable (P i)
  have ha := addr_inj hz hfit
  have hp := active_occupied M z e
  have hc := filled_collar M hfill
  have pin' : Nonempty (Subtype (outside P)) := has_outside e ha hN
  have ht₁ : t ∈ Icc (1-e₁) tp := ⟨(sub_le_sub_left (min_le_left _ _) _).trans ht.1,ht.2⟩
  have ht₂ : t ∈ Icc (1-e₂) tp := ⟨(sub_le_sub_left (min_le_right _ _) _).trans ht.1,ht.2⟩
  obtain ⟨L,hL⟩ := @hcut' _ κ β t hk (hk'.trans (min_le_left _ _)) hb ht₁ P
    dec pin' (holes P Q)
    (holes_distant P Q hp hc) (holes_exterior P Q)
  have hh := actual_integral (m := m) (n := n) (χ := χ) (κ := κ) (β := β)
    hz hfit e T hT h₀ U hY L
  refine ⟨L.comp (pull (freeEquiv e ha) U),hh.le.trans (hL.trans (ee_mono ?_))⟩
  have he : count P = (Fintype.card I : ℝ) := active_count e ha
  have he' : ∑ i, pin P Q i = (N:ℝ) - Fintype.card I := pin_count e ha
  have h₁ := boundary_pins P Q hp hc hR
  rw [he'] at h₁
  have h₂ := (hlim hk (hk'.trans (min_le_right _ _)) he₂ le_rfl hb).2 j hj t ht₂
  rw [fB_eq] at h₂
  have h₃ : (Fintype.card I : ℝ) ≤ (N:ℝ) := by exact_mod_cast hN.le
  have h₄ : (N:ℝ) ≤ side j ^ 2 := by
    have h₅ := Fintype.card_le_of_injective _ ha
    rw [Fintype.card_fin,card_tor] at h₅
    rw [side_eq]
    exact_mod_cast h₅
  rw [he]
  exact simplify_cost (Nat.cast_nonneg _) (sub_nonneg.mpr h₃) hC hD j h₁ (h₃.trans h₄) h₂

end LJ.Exp.Pinned
