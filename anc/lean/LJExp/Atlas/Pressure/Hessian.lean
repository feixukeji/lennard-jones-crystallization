import LJExp.Atlas.Pressure.Laws
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The force estimate and the cutoff identity for a common bond -/

open Set Filter Topology
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration LJ.Exp.Euclidean
open Euclidean.Couple (Hess chord)

variable {m n κ β ℓ a ε C : ℝ} {χ : ℝ → ℝ}

def bond (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (v : NZ) :=
  Wz m n χ κ β (triPoint ℓ v.1)

def work (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (v : NZ) (x d : Plane) :=
  fderiv ℝ (bond m n χ κ β ℓ v) x d

lemma bond_smooth (m n : ℝ) (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8)
    (hb : 0 < β) (hl : 0 < ℓ) (v : NZ) : ContDiff ℝ 2 (bond m n χ κ β ℓ v) :=
  smooth_bond m n hχ hk hk' hb (Low.triPoint_ne_zero hl v.2)

private lemma force_mvt {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (x y d : Plane) :
    ∃ p, fderiv ℝ f x d - fderiv ℝ f y d = fderiv ℝ (fderiv ℝ f) p (x-y) d := by
  let F := fun t => fderiv ℝ f (chord x y t) d
  let D := fun t => fderiv ℝ (fderiv ℝ f) (chord x y t) (x-y) d
  have hd (t) : HasDerivAt F (D t) t := by
    have h : HasDerivAt (chord x y) (x-y) t := by
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (x-y)).const_add y
    have h' := ((hf.fderiv_right (m := 1) le_rfl).differentiable_one
      (chord x y t)).hasFDerivAt.comp_hasDerivAt t h
    simpa only [map_zero,add_zero,zero_add] using! h'.clm_apply (hasDerivAt_const t d)
  obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope F D zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  exact ⟨chord x y t,by simpa [F,D,Euclidean.Couple.chord] using he.symm⟩

private lemma hsym {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (p x y : Plane) :
    fderiv ℝ (fderiv ℝ f) p x y = fderiv ℝ (fderiv ℝ f) p y x :=
  (hf.contDiffAt.isSymmSndFDerivAt (by simp)) x y

private lemma cross_le {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (p : Plane)
    (h : ∀ x, |Hess f p x| ≤ C*‖x‖^2) (x y : Plane) :
    |fderiv ℝ (fderiv ℝ f) p x y| ≤ C*(‖x‖^2 + ‖y‖^2) / 2 := by
  have h₁ := (abs_le.mp (h (x+y))).2
  have h₂ := (abs_le.mp (h (x+y))).1
  have h₃ := (abs_le.mp (h (x-y))).2
  have h₄ := (abs_le.mp (h (x-y))).1
  simp only [Euclidean.Couple.Hess,map_add,map_sub,add_apply,sub_apply,
    hsym hf p y x,norm_add_sq_real,norm_sub_sq_real] at h₁ h₂ h₃ h₄
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

private lemma mixed_le {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (p : Plane)
    (h : ∀ x, |Hess f p x| ≤ C*‖x‖^2) (x y : Plane) :
    |fderiv ℝ (fderiv ℝ f) p x y| ≤ C * ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have h₁ := norm_pos_iff.mpr hx
  have h₂ := norm_pos_iff.mpr hy
  have hh := cross_le hf p h (‖y‖ • x) (‖x‖ • y)
  rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,
    abs_of_pos h₁,abs_of_pos h₂,norm_smul,norm_smul,Real.norm_of_nonneg h₁.le,
    Real.norm_of_nonneg h₂.le] at hh
  apply le_of_mul_le_mul_left _ (mul_pos h₁ h₂)
  linarith only [hh]

lemma cut_identity {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (p x y : Plane) (a b : ℝ) :
    fderiv ℝ (fderiv ℝ f) p (x-y) (a^2 • x-b^2 • y) =
    Hess f p (a • x-b • y) - (a-b)^2 * fderiv ℝ (fderiv ℝ f) p x y := by
  simp only [Euclidean.Couple.Hess,map_sub,map_smul,smul_apply,sub_apply,
    smul_eq_mul,hsym hf p y x]
  ring

lemma bond_curvature (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ)
    (ha : 0 < a) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ k ≤ 1/8 ∧ ∀ {κ β ℓ : ℝ}, 0 < κ → κ ≤ k → 0 < β → a ≤ ℓ →
    ∀ v : NZ, ∀ x y : Plane,
      |Hess (bond m n χ κ β ℓ v) x y - Q m n ℓ v y| ≤ ε * (Vibration.wt n v * ‖y‖^2) := by
  obtain ⟨k,hk,h⟩ := bond_second hn hm hχ ha he
  refine ⟨min k (1/8),by positivity,min_le_right _ _,?_⟩
  intro κ β ℓ hκ hκ' hb hl v x y
  have hf := bond_smooth m n hχ hκ (hκ'.trans (min_le_right _ _)) hb (ha.trans_le hl) v
  have hh (t : ℝ) := h hκ (hκ'.trans (min_le_left _ _)) hb hl v x (t • y)
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add]
  constructor
  · refine hessian_lower hf fun t => ?_
    have h₁ := (abs_le.mp (hh t)).1
    rw [Q,Low.bf_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h₁
    unfold Q bond
    linarith only [h₁]
  · refine hessian_upper hf fun t => ?_
    have h₁ := (abs_le.mp (hh t)).2
    rw [Q,Low.bf_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h₁
    unfold Q bond
    linarith only [h₁]

lemma force_origin {f : Plane → ℝ} (hf : ContDiff ℝ 2 f)
    (h : ∀ x, |f x| ≤ C*‖x‖^2) (y : Plane) : fderiv ℝ f 0 y = 0 := by
  have hd : HasDerivAt (fun t : ℝ => f (t • y)) (fderiv ℝ f 0 y) 0 := by
    simpa using! ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).smul_const y))
  have hz : f 0 = 0 := abs_nonpos_iff.mp (by simpa using h 0)
  have he := hd.tendsto_slope_zero_right.abs
  have h₁ := (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0) (a := (0:ℝ))))
  apply abs_nonpos_iff.mp
  have hh : Tendsto (fun t : ℝ => C*t*‖y‖^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h₁.const_mul C).mul_const (‖y‖^2)
  apply le_of_tendsto_of_tendsto he hh
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [zero_add,zero_smul,hz,sub_zero,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr ht'),
    inv_mul_le_iff₀ ht']
  exact (h _).trans_eq (by rw [norm_smul,Real.norm_of_nonneg ht'.le]; ring)

theorem work_estimates (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ)
    (ha : 0 < a) (he : 0 < ε) :
    ∃ k C : ℝ, 0 < k ∧ k ≤ 1/8 ∧ 0 < C ∧ ∀ {κ β ℓ : ℝ}, 0 < κ → κ ≤ k → 0 < β → a ≤ ℓ →
      ∀ v : NZ, (∀ x d, |work m n χ κ β ℓ v x d| ≤ C*Vibration.wt n v*‖x‖*‖d‖) ∧
      ∀ X Y x y : Plane, X-Y = x-y → ∀ r s : ℝ,
        let W := work m n χ κ β ℓ v
        let d := r^2 • x-s^2 • y
        let w := r • x-s • y
        Q m n ℓ v w - ε * (Vibration.wt n v * ‖w‖^2) -
          C*Vibration.wt n v*(r-s)^2*(‖x‖^2+‖y‖^2) ≤ W X d - W Y d := by
  obtain ⟨k,hk,hk₈,h⟩ := bond_curvature hn hm hχ ha he
  obtain ⟨B,_,hB⟩ := bond_upper hn hm hχ ha
  let C := sizeQ m n a + ε
  have hC := add_pos_of_nonneg_of_pos (sizeQ_nonneg hn hm a) he
  refine ⟨k,C,hk,hk₈,hC,?_⟩
  intro κ β ℓ hκ hκ' hb hl v
  have hκ₈ := hκ'.trans hk₈
  let f := bond m n χ κ β ℓ v
  have hf : ContDiff ℝ 2 f := bond_smooth _ _ hχ hκ hκ₈ hb (ha.trans_le hl) _
  have hw := wt_pos n v
  have hh (p d : Plane) : |Hess f p d| ≤ C * Vibration.wt n v * ‖d‖^2 := by
    have h₁ := h hκ hκ' hb hl v p d
    have h₂ := (abs_Q hn hm (ha.trans_le hl) v d).trans
      (mul_le_mul_of_nonneg_right (sizeQ_mono hn hm ha hl) (mul_nonneg hw.le (sq_nonneg _)))
    exact (le_trans (le_of_eq (congrArg abs (sub_add_cancel _ (Q m n ℓ v d)).symm))
      (abs_add_le _ _)).trans ((add_le_add h₁ h₂).trans_eq (by unfold C; ring))
  constructor
  · intro x d
    obtain ⟨p,hp⟩ := force_mvt hf x 0 d
    rw [force_origin hf (hB hκ hκ₈ hb hl v),sub_zero,sub_zero] at hp
    exact (congrArg abs hp).trans_le (mixed_le hf p (hh p) x d)
  intro X Y x y hxy r s W d w
  obtain ⟨p,hp⟩ := force_mvt hf X Y d
  rw [hxy,cut_identity hf p x y r s] at hp
  have h₁ := (abs_le.mp (h hκ hκ' hb hl v p w)).1
  have h₂ := (abs_le.mp (cross_le hf p (hh p) x y)).2
  have hp' : W X d - W Y d = Hess f p w - (r-s)^2 * fderiv ℝ (fderiv ℝ f) p x y := hp
  rw [hp']
  apply sub_le_sub
  · exact sub_le_iff_le_add.mpr (by change _ ≤ Hess f p w + _; unfold f; linarith only [h₁])
  have h₃ : 0 ≤ C * Vibration.wt n v * (‖x‖^2+‖y‖^2) := by positivity
  exact (mul_le_mul_of_nonneg_left (show fderiv ℝ (fderiv ℝ f) p x y ≤
    C*Vibration.wt n v*(‖x‖^2+‖y‖^2) by linarith only [h₂,h₃]) (sq_nonneg (r-s))).trans_eq
      (by ring)

end LJ.Exp.Atlas.Pressure
