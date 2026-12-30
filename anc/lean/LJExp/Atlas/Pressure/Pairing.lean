import LJExp.Atlas.Pressure.Fractional
import LJExp.Atlas.Pressure.Decay

/-! # The integrable mass profile of the trace on one square -/

open Finset MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration
open LJ.Low (Site)

def profile (δ Q : ℝ) := if Q ≤ 1 then 1 / √Q else 1 / (Q * Q^δ)

lemma profile_pos (δ : ℝ) {Q : ℝ} (hQ : 0 < Q) : 0 < profile δ Q := by
  unfold profile; split <;> positivity

def bill (δ C E : ℝ) := (fee δ + 3)*C + 2*E

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {A B : Ω → Site → Plane} {j d : ℕ} {δ Q t C E p b g a : ℝ}

lemma bill_pos (hδ : 0 < δ) (hc : 0 < C) (he : 0 < E) : 0 < bill δ C E := by
  have := fee_pos hδ
  unfold bill; positivity

def product (S : Finset Site) (A B : Site → Plane) := ∑ i ∈ S, ⟪A i,B i⟫

lemma split_product {S : Finset Site} (hs : S.Nonempty) (A B : Site → Plane) (hb : 0 < b) :
    product S A B ≤ pairing S A B + S.card*(b*‖av S A‖^2+b⁻¹*‖av S B‖^2) := by
  have h : product S A B = pairing S A B + S.card*⟪av S A,av S B⟫ := by
    simp only [product,pairing,centered,inner_sub_right,sum_sub_distrib,← sum_inner,
      ← real_inner_smul_left,av_mul hs,sub_add_cancel]
  rw [h]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (young _ _ hb) (by positivity))

lemma product_bound (hd : d = 2^j) (ht : 0 < t) (hδ : 0 < δ) (hc : 0 < C)
    (hp : 0 < p) (hb : 0 < b)
    (hi : Integrable (fun x => product (tile 0 d) (A x) (B x)) μ)
    (h : ∀ o l, 0 < l → tile o (2*l) ⊆ tile 0 d → ∀ k : Corners,
      Mean μ (fun x => ‖av (tile (corner o l k) l) (B x)-av (tile o (2*l)) (B x)‖^2)
        (C*t^δ/t*((l:ℝ)^δ)^2/(l:ℝ)^2))
    (hg : Mean μ (fun x => G (tile 0 d) (A x)) g)
    (ha : Mean μ (fun x => ‖av (tile 0 d) (A x)‖^2) a)
    (hm : Mean μ (fun x => ‖av (tile 0 d) (B x)‖^2) (C/√(t*(d:ℝ)^2))) :
    let Q := t*(d:ℝ)^2
    (∫ x, product (tile 0 d) (A x) (B x) ∂μ) ≤
      (d:ℝ)^2 * (p*g + fee δ*C*(Q^δ/Q/p) + (b*a + b⁻¹*(C/√Q))) := by
  intro Q
  have hd' : 0 < (d:ℝ) := by rw [hd]; positivity
  let q := (d:ℝ)^2*p/(d:ℝ)^δ
  have hq : 0 < q := by unfold q; positivity
  have hf := fractional (μ := μ) A B hδ (show 0 ≤ C*t^δ/t by positivity) j 0 hq
  rw [show (2:ℝ)^j = d by rw [hd]; push_cast; rfl,← hd] at hf
  obtain ⟨Y,hY,hpair⟩ := hf h
  have hs : (tile 0 d).Nonempty := card_pos.mp (by rw [tile_card,hd]; positivity)
  have he := ((hg.mul (by positivity : 0 ≤ q*(d:ℝ)^δ)).add hY).add
    (((ha.mul hb.le).add (hm.mul (inv_pos.mpr hb).le)).mul (Nat.cast_nonneg (α := ℝ)
      (tile 0 d).card))
  refine (integral_mono hi he.int fun x => (split_product hs _ _ hb).trans
    (add_le_add (hpair x) le_rfl)).trans (he.le.trans_eq ?_)
  unfold Q q
  rw [tile_card,Nat.cast_pow,Real.mul_rpow ht.le (sq_nonneg _),
    show ((d:ℝ)^2)^δ = ((d:ℝ)^δ)^2 by
      rw [← Real.rpow_two (d:ℝ),← Real.rpow_mul hd'.le,
        ← Real.rpow_mul_natCast hd'.le]; push_cast; ring_nf]
  field_simp

private lemma low_bill (hδ : 0 < δ) (hQ : 0 < Q) (hl : Q ≤ 1) (hc : 0 < C) (he : 0 < E) :
    1/√Q*C + fee δ*C*(Q^δ/Q/(1/√Q)) + (1*(C/√Q)+1⁻¹*(C/√Q)) ≤
    bill δ C E * profile δ Q := by
  have h : Q^δ ≤ 1 := Real.rpow_le_one hQ.le hl hδ.le
  have h₁ : Q^δ/Q/(1/√Q) ≤ 1/√Q := by
    field_simp
    rw [Real.sq_sqrt hQ.le]; exact mul_le_of_le_one_left hQ.le h
  rw [profile,ite_eq_left hl]
  unfold bill
  have := fee_pos hδ
  simp only [inv_one,div_eq_mul_inv] at h₁ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ fee δ*C by positivity),
    show 0 ≤ E*(√Q)⁻¹ by positivity]

private lemma high_bill (hδ : 0 < δ) (h₁ : 4*δ ≤ 1) (hl : 1 < Q) (hc : 0 < C) (he : 0 < E) :
    (Q^δ)^2*(E/(Q*(Q^δ)^4)) + fee δ*C*(Q^δ/Q/(Q^δ)^2) +
      (√Q*Q^δ*(E/Q^2)+(√Q*Q^δ)⁻¹*(C/√Q)) ≤ bill δ C E * profile δ Q := by
  have hQ := one_pos.trans hl
  have hR := Real.one_le_rpow hl.le hδ.le
  have h₂ : (Q^δ)^2 ≤ √Q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← pow_mul,Real.sq_sqrt hQ.le]
    exact small_pow hl.le h₁
  have e₁ : (Q^δ)^2*(E/(Q*(Q^δ)^4)) ≤ E/(Q*Q^δ) := by field_simp; exact hR
  have e₂ : Q^δ/Q/(Q^δ)^2 = 1/(Q*Q^δ) := by field_simp
  have e₃ : √Q*Q^δ*(E/Q^2) ≤ E/(Q*Q^δ) := by
    field_simp
    exact (mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg Q)).trans_eq (Real.mul_self_sqrt hQ.le)
  have e₄ : (√Q*Q^δ)⁻¹*(C/√Q) = C/(Q*Q^δ) := by field_simp; rw [Real.sq_sqrt hQ.le]
  rw [e₂,e₄,profile,ite_eq_right (not_le.mpr hl)]
  unfold bill
  simp only [div_eq_mul_inv] at e₁ e₃ ⊢
  linarith only [e₁,e₃,show 0 ≤ C*(Q*Q^δ)⁻¹ by positivity]

theorem tile_product (hd : d = 2^j) (ht : 0 < t) (hδ : 0 < δ) (h₁ : 4*δ ≤ 1)
    (hc : 0 < C) (he : 0 < E)
    (hi : Integrable (fun x => product (tile 0 d) (A x) (B x)) μ)
    (h : ∀ o l, 0 < l → tile o (2*l) ⊆ tile 0 d → ∀ k : Corners,
      Mean μ (fun x => ‖av (tile (corner o l k) l) (B x)-av (tile o (2*l)) (B x)‖^2)
        (C*t^δ/t*((l:ℝ)^δ)^2/(l:ℝ)^2))
    (hg : Mean μ (fun x => G (tile 0 d) (A x)) C)
    (ha : Mean μ (fun x => ‖av (tile 0 d) (A x)‖^2) (C/√(t*(d:ℝ)^2)))
    (hm : Mean μ (fun x => ‖av (tile 0 d) (B x)‖^2) (C/√(t*(d:ℝ)^2)))
    (hh : let Q := t*(d:ℝ)^2
          1 ≤ Q → Mean μ (fun x => G (tile 0 d) (A x)) (E/(Q*(Q^δ)^4)) ∧
            Mean μ (fun x => ‖av (tile 0 d) (A x)‖^2) (E/Q^2)) :
    (∫ x, product (tile 0 d) (A x) (B x) ∂μ) ≤
      (d:ℝ)^2 * (bill δ C E * profile δ (t*(d:ℝ)^2)) := by
  let Q := t*(d:ℝ)^2
  have hQ : 0 < Q := by unfold Q; rw [hd]; positivity
  rcases le_or_gt Q 1 with hl|hl
  · exact (product_bound hd ht hδ hc (by positivity : 0 < 1/√Q) one_pos hi h hg ha hm).trans
      (mul_le_mul_of_nonneg_left (low_bill hδ hQ hl hc he) (sq_nonneg _))
  obtain ⟨hg',ha'⟩ := hh hl.le
  exact (product_bound hd ht hδ hc (by positivity : 0 < (Q^δ)^2)
    (by positivity : 0 < √Q*Q^δ) hi h hg' ha' hm).trans
      (mul_le_mul_of_nonneg_left (high_bill hδ h₁ hl hc he) (sq_nonneg _))

end LJ.Exp.Atlas.Pressure
