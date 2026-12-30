import LJExp.Atlas.Pressure.Square

/-! # Pairing a gradient-controlled field with dyadic mean differences

At each subdivision the test field is paired with the change of mean
between the child and its parent. Young's inequality spends half of the
gradient budget at each level, leaving a summable cost over the tree.
-/

open Finset MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration
open LJ.Low (Site)

abbrev Corners := Fin 2 × Fin 2
def corner (o : Site) (d : ℕ) (k : Corners) : Site :=
  (o.1 + k.1.val*d, o.2 + k.2.val*d)

lemma axis_split (o : ℤ) (d : ℕ) (f : ℤ → ℝ) :
    ∑ i ∈ axis o (2*d), f i =
    ∑ k : Fin 2, ∑ i ∈ axis (o+k.val*d) d, f i := by
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,add_zero]
  have h : axis o (2*d) = axis o d ∪ axis (o+d) d := by
    ext i; simp only [axis,mem_union,mem_Ico]; omega
  rw [h,sum_union]
  exact disjoint_left.mpr fun i hi hi' => by simp only [axis,mem_Ico] at hi hi'; omega

lemma tile_split (o : Site) (d : ℕ) (f : Site → ℝ) :
    ∑ i ∈ tile o (2*d), f i = ∑ k : Corners, ∑ i ∈ tile (corner o d k) d, f i := by
  simp only [tile,corner,sum_product,Fintype.sum_prod_type]
  rw [axis_split]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm (s := univ (α := Fin 2))]
  exact sum_congr rfl fun x _ => axis_split o.2 d (fun y => f (x,y))

lemma child_sub (o : Site) (d : ℕ) (k : Corners) :
    tile (corner o d k) d ⊆ tile o (2*d) := by
  intro i hi
  obtain ⟨k,j⟩ := k
  fin_cases k <;> fin_cases j <;>
    simp [tile,axis,corner] at hi ⊢ <;> omega

def centered (A : Site → Plane) (s : Finset Site) (i : Site) := A i - av s A
def pairing (s : Finset Site) (A B : Site → Plane) := ∑ i ∈ s, ⟪A i,centered B s i⟫

lemma sum_centered (s : Finset Site) (hs : s.Nonempty) (B : Site → Plane) :
    ∑ i ∈ s, centered B s i = 0 := by
  simp only [centered,sum_sub_distrib,sum_const,← Nat.cast_smul_eq_nsmul ℝ,av_mul hs,sub_self]

lemma young (x y : Plane) {b : ℝ} (hb : 0 < b) :
    ⟪x,y⟫ ≤ b * ‖x‖^2 + b⁻¹ * ‖y‖^2 := by
  apply le_of_mul_le_mul_left _ hb
  have h := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_real_inner_le_norm x y)) hb.le
  field_simp
  nlinarith only [h,sq_nonneg (b*‖x‖-‖y‖),sq_nonneg ‖y‖,sq_nonneg (b*‖x‖)]

lemma split_pair (A B : Site → Plane) (o : Site) {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 0 < p) :
    let S := tile o (2*d)
    let T := fun k => tile (corner o d k) d
    pairing S A B ≤ (∑ k : Corners, pairing (T k) A B) + p/2*G S A +
      8*((2:ℝ)*d)^2/p * ∑ k : Corners, (d:ℝ)^2 * ‖av (T k) B-av S B‖^2 := by
  intro S T
  let b := p/(8*((2:ℝ)*d)^2)
  have hb : 0 < b := by unfold b; positivity
  have h (k : Corners) (i : Site) :
      ⟪centered A S i,centered B S i⟫ ≤
      ⟪centered A S i,centered B (T k) i⟫ + b*‖centered A S i‖^2 +
      b⁻¹ * ‖av (T k) B - av S B‖^2 := by
    have he : centered B S i = centered B (T k) i + (av (T k) B-av S B) := by unfold centered; abel
    rw [he,inner_add_right]
    linarith only [young (centered A S i) (av (T k) B - av S B) hb]
  have e (s : Finset Site) (hs : s.Nonempty) :
      ∑ i ∈ s, ⟪centered A S i,centered B s i⟫ = pairing s A B := by
    simp only [show ∀ i, centered A S i = A i - av S A from fun _ => rfl,
      inner_sub_left,sum_sub_distrib,← inner_sum,sum_centered s hs,inner_zero_right,sub_zero,pairing]
  have e₁ (k) : (T k).Nonempty := card_pos.mp (by simp [T]; positivity)
  have e₂ : S.Nonempty := card_pos.mp (by simp [S]; positivity)
  have h₁ := sum_le_sum (s := univ) fun k _ => sum_le_sum (s := T k) fun i _ => h k i
  have h₂ (f : Site → ℝ) : ∑ k, ∑ i ∈ T k, f i = ∑ i ∈ S, f i := (tile_split o d f).symm
  have e₃ (k) : ((T k).card:ℝ) = (d:ℝ)^2 := by simp [T]
  rw [h₂,e S e₂] at h₁
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,e₃,e _ (e₁ _),← mul_sum,
    mul_left_comm ((d:ℝ)^2) b⁻¹] at h₁
  have h₃ : b * (∑ k, ∑ i ∈ T k, ‖centered A S i‖^2) ≤ p/2 * G S A := by
    rw [h₂]
    refine (mul_le_mul_of_nonneg_left (tile_variance A o (show 0 < 2*d by positivity)) hb.le).trans_eq ?_
    unfold S b
    push_cast
    field_simp
    ring
  refine h₁.trans ?_
  rw [show b⁻¹ = 8*((2:ℝ)*d)^2/p by unfold b; rw [inv_div]]
  simp only [← mul_sum]
  linarith only [h₃]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem resolve (A B : Ω → Site → Plane) {C : ℝ} (hc : 0 ≤ C) (j : ℕ) (o : Site)
    {p : ℝ} (hp : 0 < p)
    (h : ∀ a d, 0 < d → tile a (2*d) ⊆ tile o (2^j) → ∀ k : Corners,
      Mean μ (fun x => ‖av (tile (corner a d k) d) (B x)-av (tile a (2*d)) (B x)‖^2) C) :
    ∃ E : Ω → ℝ, Mean μ E (16*C*((2:ℝ)^j)^4/p) ∧ ∀ x,
      pairing (tile o (2^j)) (A x) (B x) ≤ p*G (tile o (2^j)) (A x)+E x := by
  induction j generalizing o p with
  | zero =>
    refine ⟨fun _ => 0,⟨integrable_zero _ _ _,by rw [integral_zero]; positivity⟩,fun x => ?_⟩
    have e : tile o 1 = {o} := by
      ext i
      simp only [tile,axis,mem_product,mem_Ico,mem_singleton,Prod.ext_iff]
      omega
    have hn := mul_nonneg hp.le (G_nn (tile o 1) (A x))
    rw [pow_zero,e]
    rw [e] at hn
    simpa [pairing,centered,av] using hn
  | succ j ih =>
    let d := 2^j
    have hd : 0 < d := by unfold d; positivity
    rw [pow_succ' (2:ℕ) j,show (2:ℕ)^j = d from rfl] at h ⊢
    let S := tile o (2*d)
    let T := fun k => tile (corner o d k) d
    have step (k : Corners) := ih (corner o d k) (half_pos hp)
      (fun a l hl hs => h a l hl (hs.trans (child_sub o d k)))
    choose E hE hstep using step
    let F := fun k x => ‖av (T k) (B x)-av S (B x)‖^2
    have hf (k) : Mean μ (F k) C := h o d hd (Finset.Subset.refl _) k
    have hpay := (Mean.sum univ hE).add ((Mean.sum univ fun k =>
      (hf k).mul (sq_nonneg (d:ℝ))).mul (show 0 ≤ 8*((2:ℝ)*d)^2/p by positivity))
    refine ⟨_,hpay.mono ?_,fun x => ?_⟩
    · simp only [sum_const,card_univ,Corners,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
      unfold d
      push_cast
      rw [pow_succ (2:ℝ) j]
      apply le_of_eq
      field_simp
      ring
    refine (split_pair (A x) (B x) o hd hp).trans ?_
    have hh := sum_le_sum (s := univ) fun k _ => hstep k x
    have he : ∑ k, G (T k) (A x) = G S (A x) := (tile_split o d (gRow (A x))).symm
    rw [sum_add_distrib,← mul_sum] at hh
    change (∑ k, pairing (T k) (A x) (B x)) ≤ p/2 * (∑ k, G (T k) (A x)) + _ at hh
    rw [he] at hh
    change _ + p/2*G S (A x) + 8*((2:ℝ)*d)^2/p * ∑ k, (d:ℝ)^2 * F k x ≤
      p*G S (A x) + ((∑ k, E k x) + 8*((2:ℝ)*d)^2/p * ∑ k, (d:ℝ)^2 * F k x)
    linarith only [hh]

end LJ.Exp.Atlas.Pressure
