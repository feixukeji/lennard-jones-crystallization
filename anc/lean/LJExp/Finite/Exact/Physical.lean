import LJExp.Finite.Exact.Piece

/-!
# The internal physical Hamiltonian on a piece

Use the unrestricted linear field in `torus_trial` to put back exactly the
first variation of the physical energy. The reference energy is the actual
finite sum on the same set of sites. The integration variables are physical
displacements, so the right side has no scaling factor.
-/

open MeasureTheory hiding extend
open Set Filter
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Vibration Pinned
open LJ.Low (Site HF)

variable {N j : ℕ} {S : Finset Site} {z : Fin N → Site}
  {κ β ℓ m n A c tp : ℝ} {short : Bool} {χ : ℝ → ℝ}

def physical (m n β ℓ : ℝ) (z : Fin N → Site) (v : Fin N → Plane) :=
  ee (-β * (HF m n ((triPoint ℓ ∘ z) + v) - HF m n (triPoint ℓ ∘ z)))

def integralPiece (short : Bool) (m n κ β ℓ : ℝ) (z : Fin N → Site) :=
  ∫⁻ v in moves short κ ℓ z, physical m n β ℓ z v

lemma measurable_physical (m n β ℓ : ℝ) (z : Fin N → Site) : Measurable (physical m n β ℓ z) :=
  ((((Low.measurable_HF m n).comp (measurable_const_add (triPoint ℓ ∘ z))).sub_const _).const_mul
    (-β)).exp.ennreal_ofReal

private lemma scale (short : Bool) (m n ℓ κ : ℝ) (hb : 0 < β) (z : Fin N → Site) :
    (∫⁻ v, (moves short κ ℓ z).indicator (physical m n β ℓ z) ((√β)⁻¹ • v)) =
      ee (N * Real.log β) * integralPiece short m n κ β ℓ z := by
  have hg := (measurable_physical m n β ℓ z).indicator (moves_measurable short κ ℓ z)
  have h := Low.lint_smul (volume : Measure (Fin N → Plane))
    hg (inv_pos.mpr (Real.sqrt_pos.mpr hb))
  simp only [Low.finrank_conf,Fintype.card_fin,inv_pow,inv_inv,pow_mul,Real.sq_sqrt hb.le,
    lintegral_indicator (moves_measurable short κ ℓ z)] at h
  rw [ee,Real.exp_nat_mul,Real.exp_log hb]
  exact h

private lemma physical_eq (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ)
    (hk : 0 < κ) (hb : 0 < β) (hl : 0 < ℓ) (hz : Function.Injective z)
    {v : Fin N → Plane} (hv : (√β)⁻¹ • v ∈ moves short κ ℓ z) :
    let Y := triPoint ℓ ∘ z
    physical m n β ℓ z ((√β)⁻¹ • v) =
      ee (-(Comparison.vibrationEnergy m n χ κ β Y v +
        √β * Comparison.linearTerm m n Y v)) := by
  intro Y
  have hr (i k) : ‖((√β)⁻¹ • v) i - ((√β)⁻¹ • v) k‖ ≤ κ * ‖Y i - Y k‖ := by
    simp only [Y, Function.comp_apply, ← Low.triPoint_sub']
    exact hv.1 i k
  have hp := Real.sqrt_pos.mpr hb
  have h := Comparison.exact_change hχ hk hb ((Low.triPoint_injective hl).comp hz) hr m n
  rw [smul_inv_smul₀ hp.ne',map_smul,smul_eq_mul] at h
  rw [physical,Low.HF_energy hn hm,Low.HF_energy hn hm]
  change ee (-β * (Gen.energy m n (Y + _) - Gen.energy m n Y)) = _
  apply congrArg ee
  have h₁ : β * (√β)⁻¹ = √β := by
    rw [← div_eq_mul_inv, div_eq_iff hp.ne',Real.mul_self_sqrt hb.le]
  unfold Y at *
  linarith only [h,congrArg (· * Comparison.linearTerm m n (triPoint ℓ ∘ z) v) h₁]

private lemma integrate_piece (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ)
    (hk : 0 < κ) (hb : 0 < β) (hl : 0 < ℓ) (hz : Function.Injective z)
    (h : inside j z) (short : Bool)
    (hA : 0 ≤ A) (hw : BondBound m n χ κ β ℓ A)
    (hc : 0 < c) (hK : Continuous (Kper m n χ κ β ℓ (period j)))
    (h₀ : ∀ u, c * gradSq u ≤ Kper m n χ κ β ℓ (period j) u)
    (hs : ∀ u v : Tor (period j) → Plane, c * gradSq v ≤
      Kper m n χ κ β ℓ (period j) (u+v) + Kper m n χ κ β ℓ (period j) (u-v) -
        2 * Kper m n χ κ β ℓ (period j) u)
    (hsize : 32 * (period j:ℝ)^2 * Real.exp (-penalty short c (period j) * (κ*√β*ℓ/8)^2) ≤ 1/4)
    (i₀ : Fin N) :
    let M := period j
    ee (N * (free m n χ κ β ℓ M - Real.log β) -
      6 * A * crossing (present M z) n * (factor c * Pinned.H M) - 1) ≤
      integralPiece short m n κ β ℓ z := by
  intro M
  let P := present M z
  have ha : Function.Injective (addr M z) := addr_inj hz h.fits
  let e : Fin N ≃ Subtype P := Equiv.ofInjective _ ha
  let T := pull e.symm (LinearIsometryEquiv.refl ℝ Plane)
  have ht (x) : T x = extend P x ∘ addr M z := by
    funext i
    rw [Function.comp_apply,extend_in _ _ _ (show P (addr M z i) from ⟨i,rfl⟩)]
    rfl
  have hcount : count P = (N:ℝ) := by
    rw [count,Fintype.card_congr e.symm,Fintype.card_fin]
  obtain ⟨q,hq,-⟩ := witness h i₀
  have hpin : Nonempty (Subtype (outside P)) := ⟨⟨_,hq⟩⟩
  have hfree : Nonempty (Subtype P) := ⟨e i₀⟩
  let Y := triPoint ℓ ∘ z
  let L := √β • ((Comparison.linearTerm m n Y).toContinuousLinearMap.comp T)
  have h₁ := torus_trial P hA hw hc hK h₀ hs short (by positivity) hsize L
  rw [hcount] at h₁
  apply (ENNReal.mul_le_mul_iff_right
    (show ee (N * Real.log β) ≠ 0 from (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
    ENNReal.ofReal_ne_top).mp
  rw [← scale short m n ℓ κ hb,← pull_integral e.symm (LinearIsometryEquiv.refl ℝ Plane)]
  refine le_trans (le_of_eq ?_) (h₁.trans ?_)
  · rw [ee,ee,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    change ENNReal.ofReal _ = ENNReal.ofReal (Real.exp _)
    congr 2; ring
  refine le_trans (setLIntegral_mono' (window_measurable P short (κ*√β*ℓ/8)) ?_)
    (setLIntegral_le_lintegral _ _)
  intro x hx
  have hv : (√β)⁻¹ • T x ∈ moves short κ ℓ z := by
    rw [ht]
    exact window_moves h hk hb hl hx
  rw [indicator_of_mem hv,physical_eq hn hm hχ hk hb hl hz hv]
  have he : cutEnergy m n χ κ β ℓ P (holes P P) x =
      Comparison.vibrationEnergy m n χ κ β Y (T x) := by
    rw [ht]
    exact cut_eq (P := P) hz h.fits (fun _ hi => hi) m n χ κ β ℓ x
  rw [he]
  exact le_rfl

/-- Uniform in the shape and in the spacing. The auxiliary index is
arbitrary above a fixed threshold, subject to a single Gaussian tail test. -/
theorem physical_piece (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η₀ c C : ℝ, 0 < κ₀ ∧ κ₀ ≤ 1/100 ∧ 0 < η₀ ∧ η₀ ≤ 1/2 ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ j : ℕ in atTop, ∀ {κ β t : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < β → t ∈ Icc (1-η₀) tp →
      ∀ short : Bool,
      let M := period j
      let ℓ := ell m n t
      32 * (M:ℝ)^2 * Real.exp (-penalty short c M * (κ*√β*ℓ/8)^2) ≤ 1/4 →
      ∀ {S : Finset Site}, S.Nonempty → ∀ {N : ℕ} (e : Fin N ≃ S),
      let z := Subtype.val ∘ e
      inside j z →
        ee (N * (fBeta m n χ κ β ℓ - Real.log β) -
          C * (edges S * Pinned.H M + N * rate j)) ≤ integralPiece short m n κ β ℓ z := by
  obtain ⟨k₁,e₁,c₁,_,hk₁,hk',he₁,he',hc₁,-,h₁⟩ := torus_coercive hn hm hχ htp
  obtain ⟨k₂,e₂,c₂,_,hk₂,-,he₂,-,hc₂,-,h₂⟩ := torus_strong hn hm hχ htp
  obtain ⟨k₃,e₃,D,hk₃,he₃,-,hD,b,h₃⟩ := fB_limit hn hm hχ htp
  have ha := ell_pos hn hm (show 0 < tp by linarith)
  obtain ⟨A,hA,hw⟩ := bond_upper hn hm hχ ha
  let c := min c₁ c₂
  have hc := lt_min hc₁ hc₂
  have hf := factor_pos hc
  have hw₀ := weightSum_nonneg n
  let C := 12 * A * weightSum n * factor c + 1 + D
  refine ⟨min (1/100) (min k₁ (min k₂ k₃)),min e₁ (min e₂ e₃),c,C,
    by positivity,min_le_left _ _,by positivity,(min_le_left _ _).trans he',hc,
    by unfold C c; positivity,?_⟩
  filter_upwards [period_tendsto.eventually (h₁.and h₂),eventually_ge_atTop b] with j hj hb'
  intro κ β t hk hk₀ hb ht short M ℓ hsize S hS N e z h
  obtain ⟨-,hk₁',hk₂',hk₃'⟩ := (show κ ≤ 1/100 ∧ κ ≤ k₁ ∧ κ ≤ k₂ ∧ κ ≤ k₃ by
    simpa only [le_min_iff] using hk₀)
  have ht₁ : t ∈ Icc (1-e₁) tp := ⟨(sub_le_sub_left (min_le_left _ _) _).trans ht.1,ht.2⟩
  have ht₂ : t ∈ Icc (1-e₂) tp :=
    ⟨(sub_le_sub_left ((min_le_right _ _).trans (min_le_left _ _)) _).trans ht.1,ht.2⟩
  have ht₃ : t ∈ Icc (1-e₃) tp :=
    ⟨(sub_le_sub_left ((min_le_right _ _).trans (min_le_right _ _)) _).trans ht.1,ht.2⟩
  have hl := ell_lower hn hm (by linarith [ht₁.1]) ht.2
  have hk₈ := hk₁'.trans hk'
  have hz : Function.Injective z := Subtype.val_injective.comp e.injective
  obtain ⟨p,hp⟩ := hS
  have h₄ := integrate_piece hn hm hχ hk hb (ha.trans_le hl) hz h short hA.le
    (hw hk hk₈ hb hl) hc (continuous_Kper m n hχ hk hk₈ hb (ha.trans_le hl) M)
    (fun u => (mul_le_mul_of_nonneg_right (min_le_left _ _) (gradSq_nonneg _)).trans
      (hj.1 hk hk₁' hb ht₁ u).1)
    (fun u v => (mul_le_mul_of_nonneg_right (min_le_right _ _) (gradSq_nonneg _)).trans
      (hj.2 hk hk₂' hb ht₂ u v).1) hsize (e.symm ⟨p,hp⟩)
  refine (ee_mono ?_).trans h₄
  have hcross := (crossing_le (present M z) hn).trans (mul_le_mul_of_nonneg_left
    (boundary_edges e (show z = Subtype.val ∘ e from rfl) (addr_inj hz h.fits)) hw₀)
  have hH := H_one M
  have h₅ := mul_le_mul_of_nonneg_right hcross (show 0 ≤ 6*A*factor c*Pinned.H M from
    mul_nonneg (by unfold c; positivity) (zero_le_one.trans hH))
  have h₆ : 1 ≤ edges S * Pinned.H M := one_le_mul_of_one_le_of_one_le (edges_pos ⟨p,hp⟩) hH
  have h₇ := (h₃ hk hk₃' he₃ le_rfl hb).2 j hb' t ht₃
  rw [fB_eq] at h₇
  have h₈ : -(D * rate j) ≤ free m n χ κ β ℓ M - fBeta m n χ κ β ℓ := (abs_le.mp h₇).1
  have h₉ := mul_le_mul_of_nonneg_left h₈ (Nat.cast_nonneg (α := ℝ) N)
  have h₁₀ : 0 ≤ (12 * A * weightSum n * factor c + 1) * (N * rate j) :=
    mul_nonneg (by unfold c; positivity) (mul_nonneg (Nat.cast_nonneg _) (Vibration.rate_pos j).le)
  unfold C
  linarith only [h₅,h₆,h₉,h₁₀,mul_nonneg hD.le (zero_le_one.trans h₆)]

end LJ.Exp.Finite.Exact
