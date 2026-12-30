import LJExp.Finite.Exact.Joint
import LJExp.Atlas.Reference

/-! # The finite torus response on the hard-wall branch

The period may depend on temperature and tile size. The same period
works at every spacing in the window, for every count and every class.
-/

open Set Filter MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary Pinned

variable {m n tp κ β η J t : ℝ} {χ : ℝ → ℝ} {j : ℕ}

/-- The interval to the left of one needed for the vibrational estimate
has width at most `C J / β`. This includes `J = 0` and the endpoint. -/
theorem window_width (hn : 2 < n) (hm : n < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {η β J t : ℝ}, η ≤ 1/2 → 0 < β →
      t ∈ stressWindow m n η β J → β*(1-t) ≤ C*J := by
  have hn' : 0 < n := by linarith
  have hm' := hn'.trans hm
  have he := (abs_e hn hm).2
  let r := m/n-1
  have hr : 0 < r := sub_pos.mpr ((one_lt_div hn').mpr hm)
  let p := max 1 (1/r)
  have hp : 1 ≤ p := le_max_left _ _
  have hp' := one_pos.trans_le hp
  have hrp : 1 ≤ r*p := by
    rw [mul_comm]; exact (div_le_iff₀ hr).mp (le_max_right _ _)
  let A := |Gen.e m n| * (n*m/2)/(m-n)
  have hA : 0 < A := div_pos (by positivity) (sub_pos.mpr hm)
  refine ⟨2*p/A,by positivity,?_⟩
  intro η β J t hη hβ ht
  have ht₀ : 1/2 ≤ t := by linarith [ht.1.1]
  have ht' : 0 < t := by linarith
  have h₁ := one_add_mul_self_le_rpow_one_add (s := t^r-1)
    (by linarith [Real.rpow_pos_of_pos ht' r]) hp
  rw [add_sub_cancel,← Real.rpow_mul ht'.le] at h₁
  have h₂ : t^(r*p) ≤ t := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht' ht.1.2 hrp
  have h₃ := Real.rpow_le_one ht'.le ht.1.2 hr.le
  have h₄ : 1-t ≤ 2*p*(t-t^(m/n)) := by
    rw [show m/n = r+1 by unfold r; ring,Real.rpow_add ht',Real.rpow_one]
    linarith only [h₁,h₂,mul_nonneg (mul_pos (by norm_num : (0:ℝ)<2) hp').le
      (mul_nonneg (sub_nonneg.mpr ht₀) (sub_nonneg.mpr h₃))]
  have h₅ : β*A*(t-t^(m/n)) ≤ J := by
    refine le_trans (le_of_eq ?_) ht.2
    rw [gT_eq hn hm ht']; unfold A; ring
  rw [div_mul_eq_mul_div,le_div_iff₀ hA]
  linarith only [mul_le_mul_of_nonneg_left h₄ (mul_pos hβ hA).le,
    mul_le_mul_of_nonneg_left h₅ hp'.le]

def torusStress (m n : ℝ) (χ : ℝ → ℝ) (κ β : ℝ) (j : ℕ) [NeZero j] (t : ℝ) :=
  Atlas.pressure m n χ κ β (ell m n t) j / 2

lemma stress_primitive [NeZero j] (hn : 2 < n) (ht : 0 < t)
    (hd : DifferentiableAt ℝ (fun a => Vibration.free m n χ κ β a j) (ell m n t))
    (he : ell m n t * deriv (fun a => Vibration.free m n χ κ β a j) (ell m n t) =
      Atlas.pressure m n χ κ β (ell m n t) j) :
    HasDerivAt (fun s => -(n/2)*Vibration.free m n χ κ β (ell m n s) j)
      (torusStress m n χ κ β j t/t) t := by
  have hn' : 0 < n := by linarith
  have hl : HasDerivAt (ell m n) (-(1/n)*ell m n t/t) t := by
    refine ((Real.hasDerivAt_rpow_const (p := -(1/n)) (Or.inl ht.ne')).const_mul
      (Gen.spacing m n)).congr_deriv ?_
    rw [Real.rpow_sub_one ht.ne']; unfold ell; ring
  refine ((hd.hasDerivAt.comp t hl).const_mul (-(n/2))).congr_deriv ?_
  rw [torusStress,← he]
  field_simp

theorem torus_stress (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k e C : ℝ, 0 < k ∧ 0 < e ∧ e ≤ 1/2 ∧ 0 < C ∧
    ∀ᶠ j : ℕ in atTop, ∀ [NeZero j] {κ β η J : ℝ}, 0 < κ → κ ≤ k → 0 < β →
      0 < η → η ≤ e → C ≤ J →
      admissibleStress η J (torusStress m n χ κ β j) ∧
      ∀ t ∈ Icc (1-η) tp, torusStress m n χ κ β j t ∈ Icc 0 J := by
  obtain ⟨k,e,C,hk,he,he',hC,h⟩ := Vibration.torus_response hn hm hχ htp
  refine ⟨k,e,C/2,hk,he,he',half_pos hC,?_⟩
  filter_upwards [h] with j hj
  intro inst κ β η J hκ hκ' hβ _ hη hJ
  have hs (t) (ht : t ∈ Icc (1-η) tp) : torusStress m n χ κ β j t ∈ Icc 0 J := by
    obtain ⟨_,_,eq,lo,hi⟩ := hj hκ hκ' hβ
      (show t ∈ Icc (1-e) tp from ⟨(sub_le_sub_left hη _).trans ht.1,ht.2⟩)
    rw [eq] at lo hi
    exact ⟨div_nonneg lo (by norm_num), (div_le_div_of_nonneg_right hi (by norm_num)).trans hJ⟩
  refine ⟨⟨⟨fun s => -(n/2)*Vibration.free m n χ κ β (ell m n s) j,?_⟩,
    fun t ht => hs t ⟨ht.1,ht.2.trans htp.le⟩⟩,hs⟩
  intro t ht
  obtain ⟨_,hd,heq,_⟩ := hj hκ hκ' hβ
    (show t ∈ Icc (1-e) tp from ⟨(sub_le_sub_left hη _).trans ht.1,ht.2.trans htp.le⟩)
  exact stress_primitive hn (by linarith [ht.1]) hd heq

end LJ.Exp.Finite.Exact
