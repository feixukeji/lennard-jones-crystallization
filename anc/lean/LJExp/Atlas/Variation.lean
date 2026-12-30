import LJExp.Atlas.Iteration
import LJExp.Deformation.Bond
import LJExp.Vibration.Stress.Response

/-! # Tests obtained by differentiating a physical bond

The linear functional in `bond_response` is uniquely determined by
the quadratic remainder. In particular its value along the dilation
ray gives the derivative appearing in the compression.
-/

open Filter Set Topology Finset
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Vibration

variable {m n κ β ℓ A : ℝ} {χ : ℝ → ℝ} {v : NZ}

abbrev Response := NZ → Plane → Plane →ₗ[ℝ] ℝ

def Expansion (F : Plane → Plane → ℝ) (n ℓ A : ℝ) (L : Response) :=
  ∀ v : NZ, ∀ a : Plane, ‖a‖ ≤ ℓ * Vibration.rad v / 2 →
    let δ := shift F (triPoint ℓ v.1) a
    Control δ (A * Vibration.wt n v * (‖a‖/Vibration.rad v)) ∧
    ∀ x, |δ x - L v x a| ≤ 2*A*Vibration.wt n v*(‖a‖/Vibration.rad v)^2*‖x‖^2

theorem expansion {a : ℝ} (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ)
    (hk : 0 < κ) (hk' : κ ≤ 1/8) (ha : 0 < a) :
    ∃ A : ℝ, 0 < A ∧ ∀ {β ℓ : ℝ}, 0 < β → a ≤ ℓ →
      ∃ L, Expansion (Wz m n χ κ β) n ℓ A L := by
  obtain ⟨C,hC,h⟩ := bond_response hn hm hχ hk hk' ha
  refine ⟨C,hC,?_⟩
  intro β ℓ hb hl
  choose L hL using h hb hl
  exact ⟨L,hL⟩

lemma quadratic_deriv {f : ℝ → ℝ} {d c : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝 0, |f t - f 0 - t*d| ≤ c*t^2) : HasDerivAt f d 0 := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have ht : Tendsto (fun t : ℝ => c*|t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (f := id) tendsto_id).abs.const_mul c : Tendsto _ (𝓝[≠] (0:ℝ)) _)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
    (fun _ => norm_nonneg _)) ?_ ht)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h] with t ht' h'
  have ht₀ : t ≠ 0 := ht'
  rw [zero_add,smul_eq_mul,show t⁻¹*(f t-f 0)-d = (f t-f 0-t*d)/t by field_simp,
    Real.norm_eq_abs,abs_div,div_le_iff₀ (abs_pos.mpr ht₀)]
  exact h'.trans_eq (by rw [← sq_abs t]; ring)

variable {F : Plane → Plane → ℝ} {L : Response} (h : Expansion F n ℓ A L)
  (hl : 0 < ℓ)

def secant (F : Plane → Plane → ℝ) (ℓ : ℝ) (v : NZ) (a x : Plane) (t : ℝ) :=
  t⁻¹ * shift F (triPoint ℓ v.1) (t • a) x

lemma small_change (hl : 0 < ℓ) (v : NZ) (a : Plane) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖t • a‖ ≤ ℓ * Vibration.rad v / 2 := by
  have := rad_pos v
  exact ((show Continuous fun t : ℝ => ‖t • a‖ by fun_prop).continuousAt.eventually
    (gt_mem_nhds (by simp; positivity : ‖(0:ℝ) • a‖ < ℓ*Vibration.rad v/2))).mono fun _ ht => ht.le

include h hl in
theorem Expansion.direction (v : NZ) (a x : Plane) :
    HasDerivAt (fun t : ℝ => F (triPoint ℓ v.1 + t • a) x) (L v x a) 0 := by
  refine quadratic_deriv (c := 2*A*Vibration.wt n v*(‖a‖/Vibration.rad v)^2*‖x‖^2) ?_
  filter_upwards [small_change hl v a] with t ht
  have he := (h v _ ht).2 x
  simp only [shift,Pi.sub_apply,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,
    mul_div_assoc,mul_pow,sq_abs] at he
  rw [zero_smul,add_zero]
  exact he.trans_eq (by ring)

include h hl in
lemma Expansion.limit (v : NZ) (a x : Plane) :
    Tendsto (secant F ℓ v a x) (𝓝[≠] 0) (𝓝 (L v x a)) := by
  unfold secant
  simpa only [shift,Pi.sub_apply,zero_smul,add_zero,zero_add,smul_eq_mul] using
    hasDerivAt_iff_tendsto_slope_zero.mp (h.direction hl v a x)

include h hl in
lemma Expansion.bound (v : NZ) (a x : Plane) :
    |L v x a| ≤ A * Vibration.wt n v * (‖a‖/Vibration.rad v) * ‖x‖^2 := by
  refine le_of_tendsto (h.limit hl v a x).abs ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (small_change hl v a)]
    with t ht ht'
  have ht₀ := abs_pos.mpr (show t ≠ 0 from ht)
  rw [secant,abs_mul,abs_inv,inv_mul_le_iff₀ ht₀]
  exact ((h v _ ht').1.1 x).trans_eq (by rw [norm_smul,Real.norm_eq_abs]; ring)

include h hl in
lemma Expansion.diff (v : NZ) (a x y : Plane) :
    |L v x a-L v y a| ≤ A * Vibration.wt n v * (‖a‖/Vibration.rad v) * (‖x‖+‖x-y‖)*‖x-y‖ := by
  refine le_of_tendsto ((h.limit hl v a x).sub (h.limit hl v a y)).abs ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (small_change hl v a)]
    with t ht ht'
  have ht₀ := abs_pos.mpr (show t ≠ 0 from ht)
  rw [secant,secant,← mul_sub,abs_mul,abs_inv,inv_mul_le_iff₀ ht₀]
  exact ((h v _ ht').1.2.2 x y).trans_eq (by rw [norm_smul,Real.norm_eq_abs]; ring)

include hl in
theorem compression_sum (h : Expansion (Wz m n χ κ β) n ℓ A L)
    {M : ℕ} [NeZero M] (u : Tor M → Plane) :
    ∑ v ∈ cut M, ∑ i, L v (Vibration.diff u v.1 i) (triPoint ℓ v.1) =
      -2*compression m n χ κ β ℓ u := by
  have e (v : NZ) (x : Plane) : HasDerivAt
      (fun a => Wz m n χ κ β (triPoint a v.1) x)
      (L v x (triPoint 1 v.1)) ℓ := by
    have hd := h.direction hl v (triPoint 1 v.1) x
    have ht := hd.comp_of_eq ℓ ((hasDerivAt_id' ℓ).sub_const ℓ) (sub_self _).symm
    rw [mul_one] at ht
    refine ht.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [Function.comp_apply,Local.triPoint_smul t,Local.triPoint_smul ℓ,
      ← add_smul,add_sub_cancel]
  have hd : HasDerivAt (fun a => ∑ v ∈ cut M, ∑ i,
      Wz m n χ κ β (triPoint a v.1) (Vibration.diff u v.1 i))
      (∑ v ∈ cut M, ∑ i, L v (Vibration.diff u v.1 i) (triPoint 1 v.1)) ℓ :=
    HasDerivAt.fun_sum fun v _ => HasDerivAt.fun_sum fun i _ => e v _
  have he : HasDerivAt (fun a => Kper m n χ κ β a M u)
      ((∑ v ∈ cut M, ∑ i, L v (Vibration.diff u v.1 i) (triPoint 1 v.1))/2) ℓ :=
    (hd.div_const 2).congr_of_eventuallyEq (Eventually.of_forall fun a => by
      dsimp only; rw [Kper_eq]; ring)
  rw [compression,he.deriv]
  simp only [Local.triPoint_smul ℓ,map_smul,smul_eq_mul,← mul_sum]
  ring

end LJ.Exp.Atlas
