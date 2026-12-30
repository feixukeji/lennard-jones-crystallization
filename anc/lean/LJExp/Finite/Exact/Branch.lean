import LJExp.Finite.Exact.ExpandedReward
import Mathlib.Analysis.Calculus.Darboux

/-!
# Choosing the reference spacing at a hard wall

The stress divided by the spacing parameter is a derivative. Darboux's
theorem therefore suffices even without a continuity estimate for the
response. Only a window where the pressure can be nonnegative is needed.
-/

open Filter Set Topology
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary
open Pinned (ee ee_mono)

variable {m n η J β ρ u t κ τ α B : ℝ} {p : Geometry} {χ : ℝ → ℝ}

def admissibleStress (η J : ℝ) (f : ℝ → ℝ) :=
  (∃ F : ℝ → ℝ, ∀ t ∈ Icc (1-η) 1, HasDerivAt F (f t/t) t) ∧
    ∀ t ∈ Icc (1-η) 1, f t ∈ Icc 0 J

lemma zero_stress (η : ℝ) (hJ : 0 < J) : admissibleStress η J (fun _ => 0) :=
  ⟨⟨fun _ => 0,fun t _ => by rw [zero_div]; exact hasDerivAt_const t _⟩,fun _ _ => ⟨le_rfl,hJ.le⟩⟩

def stressWindow (m n η β J : ℝ) := {t ∈ Icc (1-η) 1 | -β*gT m n t ≤ J}

def branchRatio (m n η β u : ℝ) (p : Geometry) (χ : ℝ → ℝ) (κ B J : ℝ) : ℝ≥0∞ :=
  max 1 (⨅ f : ℝ → ℝ, ⨅ _ : admissibleStress η J f,
    ⨆ t ∈ stressWindow m n η β J, vibrationRatio (canonical m n β t u) p χ κ B J (f t))

lemma match_branch (hn : 2 < n) (hm : n < m) (hη : 0 < η) (hη' : η ≤ 1/2) (J : ℝ) :
    ∀ᶠ β : ℝ in atTop, ∀ f : ℝ → ℝ, admissibleStress η J f →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 →
    ∃ t ∈ Icc (1-η) 1, ρ ≤ rT m n t ∧ 0 ≤ β*gT m n t+f t ∧
      (β*gT m n t+f t)*(rT m n t/ρ) = β*gT m n t+f t := by
  let a := 1-η
  have ha : 0 < a := by unfold a; linarith
  have ha' : a < 1 := by unfold a; linarith
  have hn' : 0 < n := by linarith
  have hm' := hn'.trans hm
  have h₁ : gT m n a < 0 := by
    rw [gT_eq hn hm ha]
    have h₂ : a^(m/n) < a := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt ha ha' ((one_lt_div hn').mpr hm)
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (mul_pos (abs_e hn hm).2 (by positivity)) (sub_neg.mpr h₂)) (by linarith)
  have h₂ : Tendsto (fun β : ℝ => β * -gT m n a) atTop atTop :=
    tendsto_id.atTop_mul_const (neg_pos.mpr h₁)
  filter_upwards [h₂.eventually_ge_atTop J] with β hβ f hf ρ hρ hρ'
  let G := fun t => β*gT m n t+f t
  obtain ⟨F,hF⟩ := hf.1
  have hg : ∀ t ∈ Icc a 1, HasDerivAt (fun x => β*(n/2)*eT m n x + F x) (G t/t) t := by
    intro t ht
    have ht' := ha.trans_le ht.1
    have he := (hasDerivAt_eT hn hm ht').differentiableAt.hasDerivAt
    refine ((he.const_mul (β*(n/2))).fun_add (hF t ht)).congr_deriv ?_
    unfold G gT
    field_simp
  have h₃ : G a ≤ 0 := by unfold G; linarith only [hβ,(hf.2 a ⟨le_rfl,ha'.le⟩).2]
  have h₄ : 0 ≤ G 1 := by
    rw [show G 1 = f 1 by unfold G; rw [gT_eq hn hm one_pos,Real.one_rpow]; ring]
    exact (hf.2 1 ⟨ha'.le,le_rfl⟩).1
  have root (b : ℝ) (hb : b ∈ Icc a 1) (hd : ρ ≤ rT m n b) (h : G b ≤ 0) :
      ∃ t ∈ Icc a 1, ρ ≤ rT m n t ∧ 0 ≤ G t ∧ G t*(rT m n t/ρ) = G t := by
    obtain ⟨t,ht,h₀⟩ := exists_hasDerivWithinAt_eq_of_ge_of_le (f' := fun x => G x/x) hb.2
      (fun x hx => (hg x ⟨hb.1.trans hx.1,hx.2⟩).hasDerivWithinAt)
      (div_nonpos_of_nonpos_of_nonneg h (ha.le.trans hb.1)) (div_nonneg h₄ zero_le_one)
    have ht' : G t = 0 := (div_eq_zero_iff.mp h₀).resolve_right (ha.trans_le (hb.1.trans ht.1)).ne'
    exact ⟨t,⟨hb.1.trans ht.1,ht.2⟩,hd.trans (Reference.rho_mono hn hm
      (ha.trans_le hb.1) ht.1),ht'.ge,by rw [ht',zero_mul]⟩
  rcases le_total ρ (rT m n a) with hd|hd
  · exact root a ⟨le_rfl,ha'.le⟩ hd h₃
  have hr : ContinuousOn (rT m n) (Icc a 1) := by
    intro t ht
    have ht' := ha.trans_le ht.1
    have hl := ell_pos hn hm ht'
    exact ((((Vibration.ell_cont m n ht').pow 2).const_mul (√3/2)).inv₀
      (show √3/2*ell m n t^2 ≠ 0 by positivity)).continuousWithinAt
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc ha'.le hr (show ρ ∈ Icc _ _ from ⟨hd,hρ'⟩)
  rcases le_total (G b) 0 with h|h
  · exact root b hb he.ge h
  exact ⟨b,hb,he.ge,h,by rw [he,div_self hρ.ne',mul_one]⟩

lemma expanded_test (hn : 2 < n) (hm : n < m) (hτ : 0 < τ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ t ∈ Icc (1-η) 1,
    ∀ s : ℝ, s ≤ τ/2 → ∀ {N : ℕ} (x : Fin N → Plane),
      wallHex m n τ x ≤ failures (ell m n t) s x := by
  let a := Gen.spacing m n
  have ha : 0 < a := Gen.spacing_pos hn hm
  have h₀ : ContinuousAt (fun t => ell m n t^2/a^2*(1+τ/2)) 1 :=
    (((Vibration.ell_cont _ _ one_pos).pow 2).div_const _).mul_const _
  have h₁ : ell m n 1 = a := by simp [ell,a]
  obtain ⟨η,hη,hη',h⟩ := left_interval (h₀.eventually (gt_mem_nhds
    (show ell m n 1^2/a^2*(1+τ/2) < 1+τ by rw [h₁,div_self (by positivity)]; linarith)))
  refine ⟨η,hη,hη',?_⟩
  intro t ht s hs N x
  let ℓ := ell m n t
  have hl : a ≤ ℓ := h₁.ge.trans (Vibration.ell_lower hn hm (by linarith [ht.1]) ht.2)
  have hl' := ha.trans_le hl
  have h₂ : ℓ^2/a^2*(1+τ/2) < 1+τ := h t ht
  have bound (i j : Fin N) (hij : |‖x j-x i‖^2/ℓ^2-1| ≤ s) :
      |‖x j-x i‖^2/a^2-1| ≤ τ := by
    have h₃ := div_le_div_of_nonneg_left (sq_nonneg ‖x j-x i‖)
      (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hl 2)
    have h₄ := mul_le_mul_of_nonneg_left
      (show ‖x j-x i‖^2/ℓ^2 ≤ 1+τ/2 by linarith [(abs_le.mp hij).2])
      (show 0 ≤ ℓ^2/a^2 by positivity)
    rw [show ℓ^2/a^2*(‖x j-x i‖^2/ℓ^2) = ‖x j-x i‖^2/a^2 by field_simp] at h₄
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hij).1],by linarith⟩
  have trans (i : Fin N) : Local.Hexagonal s (Gen.resc ℓ x) i → Local.Hexagonal τ (Gen.resc a x) i := by
    rintro ⟨ν,hν⟩
    refine ⟨ν,hν.ne,fun j hj hd => hν.cover j hj ((Labels.radius_iff hl').mpr
      ((Labels.radius_iff ha).mp hd |>.trans (by linarith))),?_,?_,?_⟩
    · intro k; exact (Labels.error_iff ha).mpr (bound _ _ ((Labels.error_iff hl').mp (hν.len k)))
    · intro k; exact (Labels.error_iff ha).mpr (bound _ _ ((Labels.error_iff hl').mp (hν.side k)))
    · intro k; exact (Labels.cross_iff ha _ _ _ _).mpr ((Labels.cross_iff hl' _ _ _ _).mp (hν.ccw k))
  let P := fun i => ¬Local.Hexagonal τ (Gen.resc a x) i
  let Q := fun i => ¬Local.Hexagonal s (Gen.resc ℓ x) i
  let g := fun i : Subtype P => (⟨i.val,mt (trans _) i.2⟩ : Subtype Q)
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective g fun _ _ e =>
    Subtype.ext (congrArg (fun i : Subtype Q => i.val) e))

lemma choose_branch (hn : 2 < n) (hm : n < m) (hη : 0 < η) (hη' : η ≤ 1/2) (hJ : 0 < J) :
    ∀ᶠ β : ℝ in atTop, ∀ ρ : ℝ, 0 < ρ → ρ ≤ rT m n 1 →
    ∀ u : ℝ, ∀ p : Geometry, ∀ χ : ℝ → ℝ, ∀ κ B : ℝ,
    ∃ t ∈ Icc (1-η) 1, ∃ σ ∈ Icc 0 J, ρ ≤ rT m n t ∧ 0 ≤ β*gT m n t+σ ∧
      (β*gT m n t+σ)*(rT m n t/ρ) = β*gT m n t+σ ∧
      vibrationRatio (canonical m n β t u) p χ κ B J σ ≤ ee 1*branchRatio m n η β u p χ κ B J := by
  filter_upwards [match_branch hn hm hη hη' J] with β h ρ hρ hρ' u p χ κ B
  let R := branchRatio m n η β u p χ κ B J
  have hR : 1 ≤ R := le_max_left _ _
  have hu : ∃ f : ℝ → ℝ, admissibleStress η J f ∧
      ∀ t ∈ stressWindow m n η β J, vibrationRatio (canonical m n β t u) p χ κ B J (f t) ≤ ee 1*R := by
    by_cases hr : R = ⊤
    · refine ⟨fun _ => 0,zero_stress η hJ,fun _ _ => ?_⟩
      rw [hr,ENNReal.mul_top (show ee 1 ≠ 0 from (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')]
      exact le_top
    have h₁ : R < ee 1 * R := by
      have h₂ : 1 < ee 1 := by
        rw [ee,← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr (Real.one_lt_exp_iff.mpr one_pos)
      simpa only [one_mul] using ENNReal.mul_lt_mul_left (one_pos.trans_le hR).ne' hr h₂
    have h₂ : (⨅ f : ℝ → ℝ, ⨅ _ : admissibleStress η J f,
        ⨆ t ∈ stressWindow m n η β J, vibrationRatio (canonical m n β t u) p χ κ B J (f t)) < ee 1*R :=
      lt_of_le_of_lt (le_max_right _ _) h₁
    obtain ⟨f,hf⟩ := iInf_lt_iff.mp h₂
    obtain ⟨hs,hf⟩ := iInf_lt_iff.mp hf
    refine ⟨f,hs,fun t ht => le_trans ?_ hf.le⟩
    apply le_iSup_of_le t
    apply le_iSup_of_le ht
    exact le_rfl
  obtain ⟨f,hf,hu⟩ := hu
  obtain ⟨t,ht,h₁,h₂,h₃⟩ := h f hf ρ hρ hρ'
  exact ⟨t,ht,f t,hf.2 t ht,h₁,h₂,h₃,hu t ⟨ht,by linarith only [h₂,(hf.2 t ht).2]⟩⟩

end LJ.Exp.Finite.Exact
