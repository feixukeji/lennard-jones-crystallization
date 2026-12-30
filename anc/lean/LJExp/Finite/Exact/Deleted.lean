import LJExp.Finite.Exact.OneWay

/-! # Static cost of the deleted particles

Deleted particles need not be separated from each other. Apply the
ground-state bound to them alone at a second scale to control the singular
part of the interaction. Mixed pairs are summable by separation of the
retained points.
-/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Finite.Exact
open Deformation (length)

variable {m n t p : ℝ} {I : Type} [Fintype I] {y : I → Plane}

lemma scaled_nonneg (hn : 2 < n) (hm : n < m) (hy : Function.Injective y) :
    0 ≤ scaledExcess m n y := sub_nonneg.mpr (scaled_lower hn hm one_pos hy)

lemma power_coercive (hn : 2 < n) (hm : n < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type} [Fintype I] {y : I → Plane}, Function.Injective y →
    normalizedPower m y ≤ C*(scaledExcess m n y + Fintype.card I) := by
  let t : ℝ := 1/2
  have ht : 0 < t := by norm_num [t]
  have ht' : t < 1 := by norm_num [t]
  have hn' : 0 < n := by linarith
  have hmn := sub_pos.mpr hm
  have he := (abs_e hn hm).2
  have h₀ : t^(m/n) < t := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt ht ht'
      ((one_lt_div hn').mpr hm)
  let b := |Gen.e m n| * n*(t-t^(m/n))/(m-n)
  have hb : 0 < b := by have := sub_pos.mpr h₀; unfold b; positivity
  refine ⟨(1+|Gen.e m n|)/b,by positivity,?_⟩
  intro I inst y hy
  have h₁ : b*normalizedPower m y = t*scaledEnergy m n 1 y - scaledEnergy m n t y := by
    unfold scaledEnergy b; rw [Real.one_rpow]; ring
  have h₂ := scaled_lower hn hm ht hy
  have h₃ := scaled_nonneg hn hm hy
  have h₄ := mul_le_of_le_one_left h₃ ht'.le
  have h₅ := mul_nonneg he.le h₃
  have h₆ := mul_nonneg (mul_nonneg ht.le he.le) (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  rw [div_mul_eq_mul_div,le_div_iff₀ hb,mul_comm _ b,h₁]
  have he' : (Fintype.card I:ℝ)*Gen.e m n = -(Fintype.card I * |Gen.e m n|) := by
    rw [abs_of_neg (Gen.spacingFacts m n hn hm).2.2.2.2]; ring
  unfold scaledExcess at h₄ h₅ ⊢
  rw [he'] at h₂ h₄ h₅ ⊢
  linarith only [h₂,h₄,h₅,h₆,Nat.cast_nonneg (α := ℝ) (Fintype.card I)]

def kept (P : I → Prop) (y : I → Plane) : Subtype P → Plane := fun i => y i.1
def dropped (P : I → Prop) (y : I → Plane) : {i // ¬P i} → Plane := fun i => y i.1
def lost (P : I → Prop) := Fintype.card {i // ¬P i}
def mixed (p : ℝ) (P : I → Prop) (y : I → Plane) :=
  2*(∑ j : {i // ¬P i}, ∑ i : Subtype P, directed p y i.val j.val) / Gen.Z p

lemma split_power (p : ℝ) (P : I → Prop) (y : I → Plane) :
    normalizedPower p y = normalizedPower p (kept P y) +
      normalizedPower p (dropped P y) + mixed p P y := by
  let f := directed p y
  have h (i) : ∑ j, f i j = (∑ j : Subtype P, f i j.1) + ∑ j : {j // ¬P j}, f i j.1 :=
    (Fintype.sum_subtype_add_sum_subtype P (f i)).symm
  have h₁ : ∑ i : Subtype P, ∑ j : {j // ¬P j}, f i.1 j.1 =
      ∑ j : {j // ¬P j}, ∑ i : Subtype P, f i.1 j.1 := sum_comm
  have h₂ (i j) : f i j = f j i := by unfold f directed length; rw [norm_sub_rev]
  have he : sumPower p y = sumPower p (kept P y) + sumPower p (dropped P y) +
      2*(∑ j : {j // ¬P j}, ∑ i : Subtype P, f i.1 j.1) := by
    change (∑ i, ∑ j, f i j) = _
    rw [← Fintype.sum_subtype_add_sum_subtype P]
    simp only [h,sum_add_distrib]
    rw [h₁,show ∑ j : {j // ¬P j}, ∑ i : Subtype P, f j.1 i.1 =
      ∑ j : {j // ¬P j}, ∑ i : Subtype P, f i.1 j.1 from
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => h₂ _ _]
    change (sumPower p (kept P y) + _) + (_ + sumPower p (dropped P y)) = _
    ring
  unfold normalizedPower mixed
  rw [he,add_div,add_div]

def separated_kept (P : I → Prop) (y : I → Plane) :=
  ∀ i, P i → ∀ j, j ≠ i → aLJ/2 ≤ ‖y i-y j‖

lemma mixed_bound (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type} [Fintype I] (P : I → Prop) (y : I → Plane),
    separated_kept P y → 0 ≤ mixed p P y ∧ mixed p P y ≤ C*lost P := by
  have ha := aLJ_pos
  have hz := Gen.Zn_pos hp
  obtain ⟨A,hA,h⟩ := Comparison.decay_separated hp (half_pos ha)
  let B := (2+aLJ)^p
  have hB : 0 < B := by unfold B; positivity
  refine ⟨2*(B*A)/Gen.Z p,by positivity,?_⟩
  intro I inst P y hs
  have h₁ (i : Subtype P) (j : {j // ¬P j}) :
      directed p y i.1 j.1 ≤ B * Low.dcy p (y i.1-y j.1) := by
    have he := hs _ i.2 _ (show j.1 ≠ i.1 from fun e => j.2 (e ▸ i.2))
    unfold directed length
    rw [norm_sub_rev]
    have hn : 0 < ‖y i.val-y j.val‖ := (half_pos ha).trans_le he
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2+aLJ)^(-p))
    unfold B Low.dcy
    rw [← mul_assoc,← Real.rpow_add (by positivity),neg_add_cancel,Real.rpow_zero,one_mul,
      ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    rw [← mul_div_assoc,le_div_iff₀ ha]
    linarith
  have h₂ (j : {j // ¬P j}) :
      (∑ i : Subtype P, directed p y i.1 j.1) ≤ B*A := by
    refine (sum_le_sum fun i _ => h₁ i j).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h univ (kept P y)
      (fun i _ k _ hik => hs _ i.2 _ (fun e => hik (Subtype.ext e.symm))) (y j.1)) hB.le
  unfold mixed
  refine ⟨by unfold directed length; positivity,?_⟩
  have h₃ := sum_le_sum (s := univ) fun j _ => h₂ j
  rw [sum_const,card_univ,nsmul_eq_mul] at h₃
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (by norm_num)) hz.le).trans_eq
    (by unfold lost; ring)

theorem deleted_bound (hn : 2 < n) (hm : n < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type} [Fintype I] (P : I → Prop) {y : I → Plane},
    Function.Injective y → separated_kept P y →
    normalizedPower m y ≤ normalizedPower m (kept P y) +
      C*(scaledExcess m n y + lost P) := by
  obtain ⟨A,hA,h⟩ := power_coercive hn hm
  obtain ⟨B,hB,hb⟩ := mixed_bound hn
  obtain ⟨G,hG,hg⟩ := mixed_bound (hn.trans hm)
  have hm' : 0 < m := by linarith
  have he := (abs_e hn hm).2
  have hmn := sub_pos.mpr hm
  let D := |Gen.e m n| * m*B/(m-n)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨A*(1+D)+G,by positivity,?_⟩
  intro I inst P y hi hs
  have h₁ := scaled_nonneg hn hm (hi.comp (Subtype.val_injective (p := P)))
  change 0 ≤ scaledExcess m n (kept P y) at h₁
  have h₂ : scaledExcess m n y = scaledExcess m n (kept P y) + scaledExcess m n (dropped P y) +
      |Gen.e m n| * (n*mixed m P y - m*mixed n P y)/(m-n) := by
    have hc : (Fintype.card (Subtype P):ℝ) + lost P = Fintype.card I := by
      unfold lost; exact_mod_cast Fintype.card_subtype_compl P ▸
        (show Fintype.card (Subtype P) + (Fintype.card I - Fintype.card (Subtype P)) =
          Fintype.card I from Nat.add_sub_of_le (Fintype.card_subtype_le P))
    unfold lost at hc
    unfold scaledExcess scaledEnergy
    rw [Real.one_rpow,split_power _ P y,split_power n P y,← hc]
    ring
  have h₃ : -(D*lost P) ≤ |Gen.e m n| * (n*mixed m P y - m*mixed n P y)/(m-n) := by
    unfold D
    rw [div_mul_eq_mul_div,← neg_div,div_le_div_iff_of_pos_right hmn]
    have hn' : 0 < n := by linarith
    linarith only [mul_nonneg (mul_pos he hn').le (hg P y hs).1,
      mul_le_mul_of_nonneg_left (hb P y hs).2 (mul_pos he hm').le]
  have h₄ : scaledExcess m n (dropped P y) ≤ scaledExcess m n y + D*lost P := by
    linarith only [h₁,h₂,h₃]
  have h₅ : normalizedPower m (dropped P y) ≤ A*(scaledExcess m n (dropped P y)+lost P) :=
    h (hi.comp Subtype.val_injective)
  rw [split_power _ P y]
  linarith only [h₅,mul_le_mul_of_nonneg_left h₄ hA.le,(hg P y hs).2,
    mul_nonneg (show 0 ≤ A*D+G by positivity) (scaled_nonneg hn hm hi)]

end LJ.Exp.Finite.Exact
