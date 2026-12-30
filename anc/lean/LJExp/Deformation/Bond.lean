import LJExp.Deformation.Variation

/-! # Uniform perturbations of physical bonds -/

open Filter Set
noncomputable section
namespace LJ.Exp.Deformation
open LJ Vibration

variable {χ : ℝ → ℝ} {m n κ β r ℓ l A B : ℝ} {z a : Plane}

private lemma scaled_shift (hk : 0 < κ) (hb : 0 < β) (hr : 0 < r) (hz : ‖z‖ = 1)
    (ha : ‖a‖ ≤ 1/2) (m n : ℝ) (χ : ℝ → ℝ) :
    shift (Wz m n χ κ β) (r • z) (r • a) =
      fun x => ((β / (m-n)) •
        ((n*r^(-m)) • shift (profile χ κ m) z a -
          (m*r^(-n)) • shift (profile χ κ n) z a)) ((√β*r)⁻¹ • x) := by
  have h := norm_ne_zero_iff.mp (by rw [hz]; norm_num : ‖z‖ ≠ 0)
  have e (w : Plane) (hw : w ≠ 0) (x : Plane) := bond_scale m n χ hk hb hr hw ((√β*r)⁻¹ • x)
  funext x
  have e₁ := e (z+a) (add_ne hz ha) x
  have e₂ := e z h x
  rw [smul_inv_smul₀ (by positivity : √β*r ≠ 0)] at e₁ e₂
  simp only [shift,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,← smul_add,e₁,e₂]
  ring

private lemma scaled_response (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ)
    (hk : 0 < κ) (hk' : κ ≤ 1/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β r : ℝ}, 0 < β → 0 < r →
      ∀ z : Plane, ‖z‖ = 1 → ∃ L : Plane → Plane →ₗ[ℝ] ℝ,
      ∀ a : Plane, ‖a‖ ≤ 1/2 →
      let δ := shift (Wz m n χ κ β) (r • z) (r • a)
      let D := C * ((r^(-m)+r^(-n)) / r^2)
      Control δ (D * ‖a‖) ∧ ∀ x, |δ x - L x a| ≤ 2*D*‖a‖^2*‖x‖^2 := by
  obtain ⟨A,hA,hm'⟩ := profile_control hχ hk hk' m
  obtain ⟨B,hB,hn'⟩ := profile_control hχ hk hk' n
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  have hd := sub_pos.mpr hm
  refine ⟨(n*A+m*B)/(m-n),by positivity,?_⟩
  intro β r hb hr z hz
  let d := (√β*r)⁻¹
  let α := n * r^(-m)
  let γ := m * r^(-n)
  let c := β / (m-n)
  have hd' : 0 < d := by unfold d; positivity
  have hc : 0 < c := by unfold c; positivity
  have hα : 0 < α := by unfold α; positivity
  have hγ : 0 < γ := by unfold γ; positivity
  let L := fun (p : ℝ) (x : Plane) =>
    (fderiv ℝ (fun w => profile χ κ p w (d • x)) z).toLinearMap
  refine ⟨fun x => c • (α • L m x - γ • L n x),?_⟩
  intro a ha δ D
  obtain ⟨hf,hf'⟩ := hm' z hz a ha
  obtain ⟨hg,hg'⟩ := hn' z hz a ha
  have he : c * (α*A + γ*B) * d^2 ≤ D := by
    have hh : α*A + γ*B ≤ (n*A+m*B) * (r^(-m)+r^(-n)) := by
      unfold α γ
      linarith only [show 0 ≤ n*A*r^(-n) + m*B*r^(-m) by positivity]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hc.le)
      (sq_nonneg d)).trans_eq ?_
    unfold c d D
    rw [inv_pow,mul_pow,Real.sq_sqrt hb.le]
    field_simp
  unfold δ
  rw [scaled_shift hk hb hr hz ha]
  constructor
  · refine ((((hf.smul α).sub (hg.smul γ)).smul c).scale d).mono ?_
    rw [abs_of_pos hc,abs_of_pos hα,abs_of_pos hγ]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right he (norm_nonneg a))
  intro x
  let u := shift (profile χ κ m) z a (d • x)
  let v := shift (profile χ κ n) z a (d • x)
  have e : |c * (α * u - γ * v) - c * (α * L m x a - γ * L n x a)| ≤
      2 * D * ‖a‖^2 * ‖x‖^2 := by
    rw [show c * (α * u - γ * v) - c * (α * L m x a - γ * L n x a) =
      c*(α*(u-L m x a)-γ*(v-L n x a)) by ring,abs_mul,abs_of_pos hc]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hc.le).trans ?_
    rw [abs_mul,abs_of_pos hα,abs_mul,abs_of_pos hγ]
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hf' (d • x)) hα.le)
      (mul_le_mul_of_nonneg_left (hg' (d • x)) hγ.le)) hc.le).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hd'.le]
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ 2*‖a‖^2*‖x‖^2 by positivity)]
  exact e

/-- The same linear response works for every small change of the bond.
`l` is a lower bound on the lattice spacing. -/
theorem bond_response (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ)
    (hk : 0 < κ) (hk' : κ ≤ 1/8) (hl : 0 < l) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β ℓ : ℝ}, 0 < β → l ≤ ℓ →
      ∀ v : NZ, ∃ L : Plane → Plane →ₗ[ℝ] ℝ, ∀ a : Plane, ‖a‖ ≤ ℓ * rad v / 2 →
        let δ := shift (Wz m n χ κ β) (triPoint ℓ v.1) a
        Control δ (C * Vibration.wt n v * (‖a‖/rad v)) ∧
        ∀ x, |δ x - L x a| ≤ 2*C*Vibration.wt n v*(‖a‖/rad v)^2*‖x‖^2 := by
  obtain ⟨A,hA,h⟩ := scaled_response hn hm hχ hk hk'
  let D := (l^(-m)+l^(-n))/l^2
  let U := 1 + l⁻¹
  have hd : 0 < D := by unfold D; positivity
  have hu : 1 ≤ U := le_add_of_nonneg_right (by positivity)
  refine ⟨A*D*U^2,by positivity,?_⟩
  intro β ℓ hb hℓ v
  let z := triPoint ℓ v.1
  let r := ‖z‖
  have hl' := hl.trans_le hℓ
  have eq : r = ℓ * rad v := norm_scaled hl' v
  have hr : l ≤ r := hℓ.trans (eq.symm ▸ le_mul_of_one_le_right hl'.le (rad_one v))
  have hp := hl.trans_le hr
  have hU : ℓ⁻¹ ≤ U := by
    simpa only [one_div] using (one_div_le_one_div_of_le hl hℓ).trans (show 1/l ≤ U by unfold U; simp)
  have hz : ‖r⁻¹ • z‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hp.ne'
  obtain ⟨L,hL⟩ := h hb hp _ hz
  refine ⟨fun x => r⁻¹ • L x,?_⟩
  intro a ha δ
  have hv := rad_pos v
  have e : ‖r⁻¹ • a‖ = ℓ⁻¹ * (‖a‖/rad v) := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),eq]; field_simp
  obtain ⟨h₁,h₂⟩ := hL (r⁻¹ • a) (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp,eq]; linarith)
  rw [smul_inv_smul₀ hp.ne',smul_inv_smul₀ hp.ne',e] at h₁ h₂
  have h₃ : (r^(-m)+r^(-n))/r^2 ≤ D * Vibration.wt n v := by
    have h₃ := decay_scaled hn hm hl hℓ v !₂[1,0]
    have hu1 : ‖(!₂[1,0] : Plane)‖^2 = 1 := by rw [Low.norm_two]; norm_num
    rw [div_pow,hu1,one_div,← div_eq_mul_inv,mul_one,decay] at h₃
    exact h₃
  have h₄ := mul_le_mul_of_nonneg_left h₃ hA.le
  have hpos := wt_pos n v
  constructor
  · refine h₁.mono ?_
    have hu' : ℓ⁻¹ ≤ U^2 := hU.trans (le_self_pow₀ hu (by norm_num))
    exact (mul_le_mul h₄ (mul_le_mul_of_nonneg_right hu' (show 0 ≤ ‖a‖/rad v by positivity))
      (by positivity) (by positivity)).trans_eq (by ring)
  intro x
  have hs := h₂ x
  rw [map_smul,smul_eq_mul] at hs
  refine hs.trans ?_
  rw [mul_pow]
  have hu' := pow_le_pow_left₀ (by positivity) hU 2
  have h₅ := mul_le_mul h₄ hu' (sq_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right h₅ (show 0 ≤ 2*(‖a‖/rad v)^2*‖x‖^2 by positivity)]

end LJ.Exp.Deformation
