import LJExp.Deformation.Physical
import LJExp.Deformation.Bond

/-! # Reduction of the physical energy to its harmonic part

The comparison holds simultaneously at zero and for second differences
about arbitrary base displacements. It uses physical distances throughout.
-/

open Filter Set Finset
noncomputable section
namespace LJ.Exp.Deformation
open LJ Vibration

def clean {I : Type} (K : I → Prop) (y : I → Plane) (q R : ℝ) :=
  ∀ i, ¬K i → ∀ j, ‖y j-y i‖ ≤ R*aLJ → Local.Hexagonal q y j

lemma clean.mono {I : Type} {K : I → Prop} {y : I → Plane} {q q' R R' : ℝ}
    (h : clean K y q R) (hq : q ≤ q') (hr : R' ≤ R) : clean K y q' R' := by
  intro i hi j hj
  obtain ⟨ν,hν⟩ := h i hi j (hj.trans (mul_le_mul_of_nonneg_right hr aLJ_pos.le))
  have he := mul_le_mul_of_nonneg_right hq (sq_nonneg aLJ)
  exact ⟨ν,hν.ne,hν.cover,fun k => (hν.len k).trans he,fun k => (hν.side k).trans he,hν.ccw⟩

namespace Gap
open LJ.Low

variable {m n a κ β ℓ ε : ℝ} {χ : ℝ → ℝ} {N : ℕ} {Y : Fin N → Plane}

def quad (m n : ℝ) (z d : Plane) := bf (HV m n z) d d

def harmonic (m n : ℝ) (Y v : Fin N → Plane) :=
  ∑ i, ∑ j ∈ univ.erase i, quad m n (Y j-Y i) (v j-v i)

def finiteForm (m n ℓ r : ℝ) (Y v : Fin N → Plane) :=
  ∑ i, ∑ j ∈ univ.erase i, if ‖Y j-Y i‖ / ℓ ≤ r then quad m n (Y j-Y i) (v j-v i) else 0

lemma length_eq (hl : 0 < ℓ) (Y : Fin N → Plane) (i j : Fin N) :
    length (Gen.resc ℓ Y) i j = ‖Y j-Y i‖ / ℓ := by
  rw [length, Labels.resc_norm hl]
  have := aLJ_pos
  field_simp

def decayConst (m n a : ℝ) := (a^(-m) * 2^(m-n) + a^(-n)) / a^2

lemma decayConst_pos (m n : ℝ) (ha : 0 < a) : 0 < decayConst m n a := by
  unfold decayConst; positivity

lemma physical_decay (hn : 2 < n) (hm : n < m) (ha : 0 < a) (hl : a ≤ ℓ)
    {z : Plane} (hz : 1/2 ≤ ‖z‖ / ℓ) (d : Plane) :
    decay m n z * (‖d‖ / ‖z‖)^2 ≤ decayConst m n a *
      (weight n (‖z‖ / ℓ) * ‖d‖^2) := by
  have hl' := ha.trans_le hl
  let r := ‖z‖ / ℓ
  have hr : 0 < r := (by norm_num : (0:ℝ) < 1/2).trans_le hz
  have h₁ : r^(-m) ≤ 2^(m-n) * r^(-n) := by
    have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1/2) hz
      (by linarith : -(m-n) ≤ 0)
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),inv_inv] at h
    rw [show -m = -(m-n) + -n by ring,Real.rpow_add hr]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have h₂ : decay m n z ≤ (a^(-m) * 2^(m-n) + a^(-n)) * r^(-n) := by
    rw [decay,show ‖z‖ = ℓ * r from (mul_div_cancel₀ _ hl'.ne').symm,
      Real.mul_rpow hl'.le hr.le,Real.mul_rpow hl'.le hr.le,add_mul,mul_assoc]
    exact add_le_add (mul_le_mul (Real.rpow_le_rpow_of_nonpos ha hl (by linarith)) h₁
      (by positivity) (by positivity)) (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos ha hl (by linarith)) (by positivity))
  have h₃ : (‖d‖ / ‖z‖)^2 ≤ (‖d‖ / (a*r))^2 := by
    have e : ‖z‖ = ℓ * r := (mul_div_cancel₀ _ hl'.ne').symm
    rw [e]
    gcongr
  exact (mul_le_mul h₂ h₃ (sq_nonneg _) (by positivity)).trans_eq (by
    change _ = decayConst m n a * (weight n r * _)
    unfold decayConst weight
    field_simp)

lemma sep_length (hl : 0 < ℓ)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖Gen.resc ℓ Y i-Gen.resc ℓ Y j‖)
    (i j : Fin N) (hij : j ≠ i) : 1/2 ≤ ‖Y j-Y i‖ / ℓ := by
  rw [← length_eq hl, length, le_div_iff₀ aLJ_pos]
  linarith only [hs j i hij]

theorem bond_approx (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ)
    (ha : 0 < a) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ {κ β ℓ : ℝ}, 0 < κ → κ ≤ k → 0 < β → a ≤ ℓ →
      ∀ z : Plane, 1/2 ≤ ‖z‖ / ℓ → ∀ x d : Plane,
        let W := Wz m n χ κ β z
        let Q := quad m n z d
        let E := ε * (weight n (‖z‖ / ℓ) * ‖d‖^2)
        |W d - Q / 2| ≤ E ∧ |W (x+d) + W (x-d) - 2 * W x - Q| ≤ E := by
  let A := decayConst m n a
  have hA : 0 < A := decayConst_pos m n ha
  obtain ⟨C,hC,h₁⟩ := Wz_remainder hn hm hχ
  obtain ⟨k,hk,h₂⟩ := Wz_second hn hm hχ (div_pos he hA)
  refine ⟨min k (min (1/8) (ε/A/(2*C))),by positivity,?_⟩
  intro κ β ℓ hκ hκ' hb hl z hz x d W Q E
  have hne : z ≠ 0 := by rintro rfl; simp at hz; norm_num at hz
  have h := (mul_le_mul_of_nonneg_left (physical_decay hn hm ha hl hz d) (div_pos he hA).le)
  change _ ≤ ε / A * (A * _) at h
  rw [← mul_assoc (ε/A) A,div_mul_cancel₀ _ hA.ne'] at h
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp hκ'
  obtain ⟨h₅,h₆⟩ := le_min_iff.mp h₄
  rw [le_div_iff₀ (by positivity)] at h₆
  constructor
  · have hh := h₁ hκ h₅ hb z d hne
    rw [Lz_eq _ _ hne] at hh
    have hD := decay_nonneg m n z
    refine hh.trans (le_trans ?_ h)
    have hh' := mul_le_mul_of_nonneg_right
      (show C * min (2*κ) (‖d‖/(√β * ‖z‖)) ≤ ε/A by
        linarith only [h₆,mul_le_mul_of_nonneg_left (min_le_left (2*κ) (‖d‖/(√β * ‖z‖))) hC.le])
      (mul_nonneg hD (sq_nonneg (‖d‖ / ‖z‖)))
    linarith only [hh']
  · have hh := h₂ hκ h₃ hb z hne x d
    rw [mul_assoc (ε/A)] at hh
    exact hh.trans h

theorem physical_approx (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ)
    (ha : 0 < a) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ {κ β ℓ : ℝ}, 0 < κ → κ ≤ k → 0 < β → a ≤ ℓ →
      ∀ {N : ℕ} (Y : Fin N → Plane) (K : Fin N → Prop),
      let y := Gen.resc ℓ Y
      (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) → Buffered K y →
      ∀ u v, Labels.Locked K v →
      let J := Comparison.vibrationEnergy m n χ κ β Y
      |J v - harmonic m n Y v / 4| ≤ ε * shortSq y v ∧
      |J (u+v) + J (u-v) - 2*J u - harmonic m n Y v / 2| ≤ ε * shortSq y v := by
  have hp := formCost_nn n
  let e := ε/(formCost n+1)
  have he' : 0 < e := by unfold e; positivity
  obtain ⟨k,hk,h⟩ := bond_approx hn hm hχ ha he'
  refine ⟨k,hk,?_⟩
  intro κ β ℓ hκ hκ' hb hl N Y K y hs hc u v hv J
  let F := fun (w : Fin N → Plane) i j => Wz m n χ κ β (Y j-Y i) (w j-w i)
  let Q := fun i j => quad m n (Y j-Y i) (v j-v i)
  let E := fun i j => e * (weight n (length y i j) * ‖v j-v i‖^2)
  have hpair (i j) (hj : j ∈ univ.erase i) :
      |F v i j - Q i j/2| ≤ E i j ∧
      |F (u+v) i j + F (u-v) i j - 2*F u i j - Q i j| ≤ E i j := by
    have hl' := ha.trans_le hl
    simp only [F,Q,E,y,length_eq hl',Pi.add_apply,Pi.sub_apply,add_sub_add_comm,sub_sub_sub_comm]
    exact h hκ hκ' hb hl _ (sep_length hl' hs i j (mem_erase.mp hj).1) (u j-u i) (v j-v i)
  have bound (G : Fin N → Fin N → ℝ) (hG : ∀ i j, j ∈ univ.erase i → |G i j| ≤ E i j) :
      |∑ i, ∑ j ∈ univ.erase i, G i j| ≤ ε * shortSq y v := by
    have h₁ : e * formCost n ≤ ε := by
      unfold e; rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; linarith
    have h₂ : e * physicalForm n y v ≤ ε * shortSq y v :=
      (mul_le_mul_of_nonneg_left (physical_bound hn hs hc hv) he'.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₁ (shortSq_nn _ _))
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ h₂)
    simp only [physicalForm,mul_sum]
    refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (hG i)).trans_eq ?_)
    exact sum_congr (by ext j; simp) (fun _ _ => rfl)
  have h₁ := bound _ (fun i j hj => (hpair i j hj).1)
  have h₂ := bound _ (fun i j hj => (hpair i j hj).2)
  simp only [sum_sub_distrib,sum_add_distrib,← sum_div,← mul_sum,abs_le] at h₁ h₂
  simp only [J,Pinned.energy_pairs,harmonic,abs_le]
  unfold F Q at h₁ h₂
  have hp' := mul_nonneg he.le (shortSq_nn y v)
  constructor <;> constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hp']

end Gap
end LJ.Exp.Deformation
