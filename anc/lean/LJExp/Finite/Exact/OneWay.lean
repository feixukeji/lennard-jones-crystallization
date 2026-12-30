import LJExp.Finite.Exact.Dilation

/-! # Interpolation of powers and the static expansion identity

All energies use ordered pairs with the factor one half. In particular
the comparison between exponents also applies to an empty retained set.
-/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (HF)
open Deformation (length clean)

variable {m n p t q ℓ : ℝ} {I : Type} [Fintype I] {y Y : I → Plane} {K : I → Prop}

def normalizedPower (p : ℝ) (y : I → Plane) := sumPower p y / Gen.Z p

def defectPower (p : ℝ) (y : I → Plane) (A : ℝ) :=
  normalizedPower p y - Fintype.card I + p/2*(A-Fintype.card I)

def scaledEnergy (m n t : ℝ) (y : I → Plane) :=
  |Gen.e m n| * (n*t^(m/n)*normalizedPower m y - m*t*normalizedPower n y)/(m-n)

def scaledExcess (m n : ℝ) (y : I → Plane) :=
  scaledEnergy m n 1 y - Fintype.card I * Gen.e m n

lemma power_energy (hn : 2 < n) (hm : n < m) (ht : 0 < t) (Y : I → Plane) :
    HF m n Y = scaledEnergy m n t (Gen.resc (ell m n t) Y) := by
  have ha := Gen.spacing_pos hn hm
  have hl := ell_pos hn hm ht
  have hn' : 0 < n := by linarith
  have he : |Gen.e m n| = (1/2)*Gen.spacing m n^(-n)*Gen.Z n := by
    obtain ⟨_,_,_,h₁,h₂⟩ := Gen.spacingFacts m n hn hm
    rw [abs_of_neg h₂,h₁]; ring
  have hz := Gen.Zn_pos hn
  have hz' := Gen.Zm_pos hn hm
  have he' : |Gen.e m n| = (1/2)*Gen.spacing m n^(-m)*Gen.Z m := by
    have h₁ : Gen.spacing m n^(-n) = Gen.spacing m n^(-m)*(Gen.Z m/Gen.Z n) := by
      rw [← Gen.spacing_rpow hn hm,← Real.rpow_add ha]; congr 1; ring
    rw [he,h₁]; field_simp
  let y := Gen.resc (ell m n t) Y
  have h₁ (s : ℝ) (i j : I) : ‖Y i-Y j‖^(-s) =
      Gen.spacing m n^(-s)*t^(s/n)*directed s y i j := by
    rw [norm_sub_rev,Deformation.bond_length hl,Real.mul_rpow hl.le
      (show 0 ≤ length (Gen.resc (ell m n t) Y) i j from div_nonneg (norm_nonneg _) aLJ_pos.le),ell,Real.mul_rpow ha.le
        (Real.rpow_pos_of_pos ht _).le,← Real.rpow_mul ht.le,
      show -(1/n)*-s = s/n by ring]
    rfl
  have h₂ : |Gen.e m n| * normalizedPower n y = (1/2)*Gen.spacing m n^(-n)*sumPower n y := by
    rw [he,normalizedPower]; field_simp
  have h₃ : |Gen.e m n| * normalizedPower m y = (1/2)*Gen.spacing m n^(-m)*sumPower m y := by
    rw [he',normalizedPower]; field_simp
  have h₄ : HF m n Y =
      (1/2)*((n*(Gen.spacing m n^(-m)*t^(m/n)*sumPower m y) -
        m*(Gen.spacing m n^(-n)*t*sumPower n y))/(m-n)) := by
    simp only [HF,Gen.V,h₁,div_self hn'.ne',Real.rpow_one,← sum_div,
      sum_sub_distrib,← mul_sum,sumPower]
  rw [h₄,scaledEnergy]
  change _ = |Gen.e m n| * (n*t^(m/n)*normalizedPower m y - m*t*normalizedPower n y)/(m-n)
  rw [← mul_div_assoc,mul_sub |Gen.e m n|,mul_left_comm |Gen.e m n|,h₃,
    mul_left_comm |Gen.e m n|,h₂]; ring

lemma scaled_lower (hn : 2 < n) (hm : n < m) (ht : 0 < t) (hy : Function.Injective y) :
    Fintype.card I * Gen.e m n ≤ scaledEnergy m n t y := by
  have ha := aLJ_pos
  have hl := ell_pos hn hm ht
  let Y := (ell m n t / aLJ) • y
  have hi : Function.Injective Y := (smul_right_injective Plane (div_pos hl ha).ne').comp hy
  have he : Gen.resc (ell m n t) Y = y := by
    funext i
    unfold Y
    rw [Gen.resc,Pi.smul_apply,smul_smul,
      show aLJ/ell m n t*(ell m n t/aLJ) = 1 by field_simp,one_smul]
  have h := Low.EF_ge hn hm (Low.im Y)
  rwa [Low.card_im hi,Low.EF_im' _ _ hi,power_energy hn hm ht,he] at h

lemma defect_interpolate (hm : 2 < m) (hp : m < p) (hy : Function.Injective y) (A : ℝ) :
    p*defectPower m y A ≤ m*defectPower p y A := by
  have he' := (abs_e hm hp).2
  have he := abs_of_neg (Gen.spacingFacts p m hm hp).2.2.2.2
  have h := scaled_lower hm hp one_pos hy
  rw [scaledEnergy,Real.one_rpow,mul_one,mul_one,le_div_iff₀ (sub_pos.mpr hp),he] at h
  apply le_of_mul_le_mul_left _ he'
  unfold defectPower
  rw [he]
  linarith only [h]

theorem separated_power (hm : 2 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type} [Fintype I] {K : I → Prop} {q ℓ : ℝ} {Y : I → Plane},
    0 < ℓ → q ≤ 1/10000 →
    let y := Gen.resc ℓ Y
    (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) → clean K y q 4 →
      defectPower m y (Faces.freeArea ℓ q K Y) ≤ C*(Labels.kCount K+Labels.strain q y) := by
  let p := m+4
  have hp : 4 < p := by unfold p; linarith
  have hp' : m < p := by unfold p; linarith
  have hp₀ : 0 < p := by linarith
  have hm₀ : 0 < m := by linarith
  obtain ⟨C,hC,h⟩ := large_power hp
  refine ⟨m*C/p,by positivity,?_⟩
  intro I inst K q ℓ Y hl hq y hs hc
  have hi : Function.Injective y := by
    intro i j he
    by_contra hne
    have hh := hs i j hne
    rw [he,sub_self,norm_zero] at hh; linarith [aLJ_pos]
  rw [div_mul_eq_mul_div,le_div_iff₀ hp₀,mul_comm _ p]
  exact (defect_interpolate hm hp' hi _).trans
    ((mul_le_mul_of_nonneg_left (h hl hq hs hc) hm₀.le).trans_eq (mul_assoc ..).symm)

lemma expansion_identity (hn : 2 < n) (hm : n < m) (ht : 0 < t) (Y : I → Plane) (A : ℝ) :
    let y := Gen.resc (ell m n t) Y
    HF m n Y - muT m n t*Fintype.card I + gT m n t*A =
      t*scaledExcess m n y +
        (|Gen.e m n| * n*(t^(m/n)-t)/(m-n))*defectPower m y A := by
  intro y
  rw [power_energy hn hm ht,muT,gT_eq hn hm ht,scaledExcess,scaledEnergy,scaledEnergy,
    Real.one_rpow,eT,defectPower]
  have he : Gen.e m n = -|Gen.e m n| := by
    rw [abs_of_neg (Gen.spacingFacts m n hn hm).2.2.2.2,neg_neg]
  have hne := (sub_pos.mpr hm).ne'
  rw [show (Fintype.card I:ℝ) * Gen.e m n = Fintype.card I * -|Gen.e m n| by
    exact congrArg ((Fintype.card I:ℝ)*·) he]
  unfold y
  field_simp; ring

end LJ.Exp.Finite.Exact
