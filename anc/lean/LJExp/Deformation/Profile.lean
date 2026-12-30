import LJExp.Pinned.Stress
import LJExp.Pinned.Main

/-! # The cutoff bond on a fixed length scale

Both the base vector and the difference are divided by the same length.
The two powers then have a common compact region for the nonlinear term.
-/

open Filter Set Topology
noncomputable section
namespace LJ.Exp.Deformation
open LJ Low Vibration

variable {χ : ℝ → ℝ} {κ β r : ℝ} {z x : Plane}

def quad (p : ℝ) (z x : Plane) := bf (pH (p/2) z) x x / 2

def profile (χ : ℝ → ℝ) (κ p : ℝ) (z x : Plane) :=
  quad p z x + χ (‖x‖ / (κ * ‖z‖)) *
    ((‖z + x‖^2)^(-(p/2)) - (‖z‖^2)^(-(p/2)) - pL (p/2) z x - quad p z x)

lemma profile_far (hχ : IsCutoff χ) (hk : 0 < κ) (hz : z ≠ 0)
    (hx : 2 * (κ * ‖z‖) ≤ ‖x‖) (p : ℝ) : profile χ κ p z x = quad p z x := by
  rw [profile,hχ.zero _ ((le_div_iff₀ (by positivity)).mpr hx),zero_mul,add_zero]

private lemma smooth_quad (p : ℝ) (hz : z ≠ 0) (x : Plane) :
    ContDiffAt ℝ 4 (Function.uncurry (quad p)) (z,x) := by
  have h : ‖(z,x).1‖^2 ≠ 0 := by dsimp; positivity
  change ContDiffAt ℝ 4 (fun t : Plane × Plane => quad p t.1 t.2) (z,x)
  simp only [quad,bf_pH]
  have e : ContDiffAt ℝ 4 (fun t : Plane × Plane => ‖t.1‖^2) (z,x) :=
    contDiffAt_fst.norm_sq ℝ
  exact ((e.rpow contDiffAt_const h).mul
    ((contDiffAt_const.mul ((contDiffAt_snd.norm_sq ℝ).div e h)).add
      (contDiffAt_const.mul (((ContDiffAt.inner ℝ contDiffAt_fst contDiffAt_snd).div e h).pow 2)))).div_const _

private lemma smooth_weight (hχ : IsCutoff χ) (hk : 0 < κ) (hz : z ≠ 0) (x : Plane) :
    ContDiffAt ℝ 4 (fun t : Plane × Plane => χ (‖t.2‖ / (κ * ‖t.1‖))) (z,x) := by
  have h : κ * ‖(z,x).1‖ ≠ 0 := by dsimp; positivity
  by_cases hx : x = 0
  · subst x
    have ht : ContinuousAt (fun t : Plane × Plane => ‖t.2‖ / (κ * ‖t.1‖)) (z,0) :=
      continuousAt_snd.norm.div (continuousAt_fst.norm.const_mul _) h
    refine (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ht.eventually (gt_mem_nhds (a := 1) (by simp))] with t ht'
    exact hχ.one _ (by positivity) ht'.le
  exact (hχ.smooth.of_le (by norm_num : (4 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))).contDiffAt.comp
    (z,x) ((contDiffAt_snd.norm ℝ hx).div (contDiffAt_const.mul (contDiffAt_fst.norm ℝ hz)) h)

theorem smooth_profile (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8)
    (p : ℝ) (hz : z ≠ 0) (x : Plane) :
    ContDiffAt ℝ 4 (Function.uncurry (profile χ κ p)) (z,x) := by
  have q := smooth_quad p hz x
  have hp := norm_pos_iff.mpr hz
  by_cases hx : 2 * (κ * ‖z‖) < ‖x‖
  · refine q.congr_of_eventuallyEq ?_
    have h : Continuous (fun t : Plane × Plane => ‖t.2‖ - 2 * (κ * ‖t.1‖)) := by fun_prop
    filter_upwards [h.continuousAt.eventually (lt_mem_nhds (sub_pos.mpr hx)),
      (continuous_fst.continuousAt (x := (z,x))).eventually_ne hz] with t ht htz
    exact profile_far hχ hk htz (sub_pos.mp ht).le _
  have hh : ‖z+x‖^2 ≠ 0 := by
    have hh : z+x ≠ 0 := by
      intro e
      have he : ‖z‖ = ‖x‖ := by rw [eq_neg_of_add_eq_zero_left e,norm_neg]
      nlinarith [not_lt.mp hx]
    positivity
  have h : ‖z‖^2 ≠ 0 := by positivity
  have a : ContDiffAt ℝ 4 (fun t : Plane × Plane => ‖t.1‖^2) (z,x) :=
    contDiffAt_fst.norm_sq ℝ
  have b : ContDiffAt ℝ 4 (fun t : Plane × Plane => ‖t.1+t.2‖^2) (z,x) :=
    (contDiffAt_fst.add contDiffAt_snd).norm_sq ℝ
  have c : ContDiffAt ℝ 4 (fun t : Plane × Plane => pL (p/2) t.1 t.2) (z,x) :=
    (a.rpow contDiffAt_const h).mul
      (contDiffAt_const.mul ((ContDiffAt.inner ℝ contDiffAt_fst contDiffAt_snd).div a h))
  exact q.add ((smooth_weight hχ hk hz x).mul
    ((((b.rpow contDiffAt_const hh).sub (a.rpow contDiffAt_const h)).sub c).sub q))

lemma profile_zero (χ : ℝ → ℝ) (κ p : ℝ) (z : Plane) : profile χ κ p z 0 = 0 := by
  simp [profile,quad,pL,bf_pH]

lemma profile_deriv_zero (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8)
    (p : ℝ) (hz : z ≠ 0) : fderiv ℝ (profile χ κ p z) 0 = 0 := by
  have sm : DifferentiableAt ℝ (profile χ κ p z) 0 :=
    ((smooth_profile hχ hk hk' p hz 0).comp (f := fun x => (z,x)) 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  ext v
  have l : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have s : HasFDerivAt (profile χ κ p z) (fderiv ℝ (profile χ κ p z) 0) ((0:ℝ) • v) := by
    rw [zero_smul]; exact sm.hasFDerivAt
  have h := s.comp_hasDerivAt (0:ℝ) l
  have hp := pow_first (p/2) z v (s := 0) (by simpa using hz)
  rw [zero_smul,add_zero] at hp
  have hd := (hp.sub_const ((‖z‖^2)^(-(p/2)))).fun_sub
    ((hasDerivAt_id' (0:ℝ)).mul_const (pL (p/2) z v))
  have e : HasDerivAt (profile χ κ p z ∘ fun t : ℝ => t • v) 0 0 := by
    rw [one_mul,sub_self] at hd
    refine hd.congr_of_eventuallyEq ?_
    have hc : Continuous (fun t : ℝ => ‖t • v‖ / (κ * ‖z‖)) := by fun_prop
    filter_upwards [(hc.continuousAt (x := 0)).eventually (gt_mem_nhds (a := 1) (by simp))]
      with t ht
    simp only [Function.comp_apply,profile,hχ.one _ (by positivity) ht.le,pL,real_inner_smul_right]
    ring
  exact h.unique e

private lemma power_scale (p : ℝ) (hr : 0 < r) (x : Plane) :
    ‖r • x‖ ^ (-p) = r ^ (-p) * (‖x‖ ^ 2) ^ (-(p/2)) := by
  rw [norm_smul,Real.norm_of_nonneg hr.le,Real.mul_rpow hr.le (norm_nonneg _),
    ← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg _)]
  congr 2; push_cast; ring

private lemma scale_terms (p b : ℝ) (hr : 0 < r) (z x : Plane) :
    pL (p/2) (r • z) ((b*r) • x) = r ^ (-p) * b * pL (p/2) z x ∧
    quad p (r • z) ((b*r) • x) = r ^ (-p) * b^2 * quad p z x := by
  simp only [quad,bf_smul,bf_pH,pL,norm_smul,Real.norm_of_nonneg hr.le,real_inner_smul_left,
    real_inner_smul_right,mul_pow,Real.mul_rpow (sq_nonneg r) (sq_nonneg _),sq_rpow r hr,
    div_eq_mul_inv,mul_inv_rev,inv_pow]
  constructor <;> field_simp

lemma bond_scale (m n : ℝ) (χ : ℝ → ℝ) (hk : 0 < κ) (hb : 0 < β) (hr : 0 < r)
    (hz : z ≠ 0) (x : Plane) :
    Wz m n χ κ β (r • z) ((√β*r) • x) =
      β * ((n * r ^ (-m) * profile χ κ m z x - m * r ^ (-n) * profile χ κ n z x) / (m-n)) := by
  have hs := Real.sqrt_pos.mpr hb
  have h : r • z ≠ 0 := smul_ne_zero hr.ne' hz
  have eq : r • z + (√β)⁻¹ • ((√β*r) • x) = r • (z+x) := by
    rw [smul_smul,inv_mul_cancel_left₀ hs.ne',smul_add]
  have rat : ‖(√β*r) • x‖ / (κ * √β * ‖r • z‖) = ‖x‖ / (κ * ‖z‖) := by
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hr.le,Real.norm_of_nonneg (by positivity)]
    field_simp
  have he : Lz m n (r • z) ((√β*r) • x) =
      β * ((n * r ^ (-m) * quad m z x - m * r ^ (-n) * quad n z x) / (m-n)) := by
    rw [Lz_eq _ _ h,bf_HV]
    have hm := (scale_terms m (√β) hr z x).2
    have hn := (scale_terms n (√β) hr z x).2
    rw [Real.sq_sqrt hb.le] at hm hn
    unfold quad at hm hn
    rw [show bf (pH (m/2) (r • z)) ((√β*r) • x) ((√β*r) • x) =
      2 * (r ^ (-m) * β * quad m z x) by unfold quad; linarith only [hm],
      show bf (pH (n/2) (r • z)) ((√β*r) • x) ((√β*r) • x) =
      2 * (r ^ (-n) * β * quad n z x) by unfold quad; linarith only [hn]]
    ring
  rw [Wz,he,rat,eq,deriv_V m n h,LV,(scale_terms m _ hr z x).1,(scale_terms n _ hr z x).1,
    Gen.V,Gen.V,power_scale _ hr,power_scale _ hr,power_scale _ hr,power_scale _ hr]
  unfold profile
  have hs' := Real.sq_sqrt hb.le
  generalize √β = b at hs' ⊢
  rw [← hs']
  ring

end LJ.Exp.Deformation
