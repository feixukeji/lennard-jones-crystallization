import LJExp.Atlas.Pressure.Test

/-! # Poincaré inequality in integer basis coordinates -/

open Finset
open scoped Classical RealInnerProductSpace
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration
open LJ.Low (Site)

def axis (x : ℤ) (d : ℕ) := Finset.Ico x (x+(d:ℤ))
def tile (o : Site) (d : ℕ) := axis o.1 d ×ˢ axis o.2 d
def av (s : Finset Site) (A : Site → Plane) : Plane := (s.card:ℝ)⁻¹ • ∑ i ∈ s, A i
def sq (s : Finset Site) (A : Site → Plane) := ∑ i ∈ s, ‖A i‖^2
def gRow (A : Site → Plane) (i : Site) :=
  ‖A (i+(1,0))-A i‖^2 + ‖A (i+(0,1))-A i‖^2
def G (s : Finset Site) (A : Site → Plane) := ∑ i ∈ s, gRow A i

lemma gRow_nn (A : Site → Plane) (i : Site) : 0 ≤ gRow A i := by unfold gRow; positivity
lemma G_nn (s : Finset Site) (A : Site → Plane) : 0 ≤ G s A :=
  sum_nonneg fun _ _ => gRow_nn _ _

lemma G_mono {s t : Finset Site} (h : s ⊆ t) (A : Site → Plane) : G s A ≤ G t A :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => gRow_nn _ _

@[simp] lemma axis_card (x : ℤ) (d : ℕ) : (axis x d).card = d := by simp [axis]

@[simp] lemma tile_card (o : Site) (d : ℕ) : (tile o d).card = d^2 := by
  simp [tile,pow_two]

lemma norm_sum_sq {α : Type} (s : Finset α) (f : α → Plane) :
    ‖∑ i ∈ s, f i‖^2 ≤ s.card * ∑ i ∈ s, ‖f i‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2).trans sq_sum_le_card_mul_sum_sq

lemma av_mul {s : Finset Site} (hs : s.Nonempty) (A : Site → Plane) :
    (s.card:ℝ) • av s A = ∑ i ∈ s, A i :=
  smul_inv_smul₀ (by exact_mod_cast (card_pos.mpr hs).ne') _

lemma av_bound {s : Finset Site} (hs : s.Nonempty) (A : Site → Plane) (x : Plane) :
    (s.card:ℝ) * ‖av s A - x‖^2 ≤ ∑ i ∈ s, ‖A i-x‖^2 := by
  have h := norm_sum_sq s (fun i => A i-x)
  rw [sum_sub_distrib,← av_mul hs,sum_const,← Nat.cast_smul_eq_nsmul ℝ,← smul_sub,
    norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),mul_pow,pow_two (s.card:ℝ), mul_assoc] at h
  exact le_of_mul_le_mul_left h (by exact_mod_cast (card_pos.mpr hs))

private lemma along_axis {x i j : ℤ} {d : ℕ} (hi : i ∈ axis x d) (hj : j ∈ axis x d)
    (f : ℤ → Plane) :
    ‖f j-f i‖^2 ≤ d * ∑ k ∈ axis x d, ‖f (k+1)-f k‖^2 := by
  suffices ∀ i j, i ∈ axis x d → j ∈ axis x d → i ≤ j →
      ‖f j-f i‖^2 ≤ d * ∑ k ∈ axis x d, ‖f (k+1)-f k‖^2 by
    rcases le_total i j with h|h
    · exact this i j hi hj h
    rw [norm_sub_rev]; exact this j i hj hi h
  intro a b ha hb hab
  let g := fun t : ℕ => f (a+t)
  have he := sum_range_sub g (b-a).toNat
  simp only [g,Nat.cast_zero,Int.toNat_of_nonneg (sub_nonneg.mpr hab),add_sub_cancel,
    add_zero,Nat.cast_succ,← add_assoc] at he
  rw [← he]
  have ht : (b-a).toNat ≤ d := by
    simp only [axis,mem_Ico] at ha hb; omega
  refine (norm_sum_sq _ _).trans (mul_le_mul (by rw [card_range]; exact_mod_cast ht)
    ?_ (by positivity) (by positivity))
  refine sum_le_sum_of_injOn (fun k : ℕ => a+k) (fun _ _ _ _ h =>
    Nat.cast_injective (add_left_cancel h)) ?_ (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  intro i hi
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  simp only [axis,mem_Ico,mem_range] at ha hb hk ⊢
  omega

lemma tile_pairs (A : Site → Plane) (o : Site) (d : ℕ) :
    (∑ i ∈ tile o d, ∑ j ∈ tile o d, ‖A j-A i‖^2) ≤ 4 * (d:ℝ)^4 * G (tile o d) A := by
  let R := fun b => ∑ x ∈ axis o.1 d, gRow A (x,b)
  let C := fun a => ∑ y ∈ axis o.2 d, gRow A (a,y)
  have pair (i) (hi : i ∈ tile o d) (j) (hj : j ∈ tile o d) :
      ‖A j-A i‖^2 ≤ 2 * ((d:ℝ)*R i.2 + d*C j.1) := by
    obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
    obtain ⟨hj₁,hj₂⟩ := mem_product.mp hj
    let p := A (j.1,i.2)
    have h₁ : ‖p-A i‖^2 ≤ d*R i.2 := by
      refine (along_axis hi₁ hj₁ (fun x => A (x,i.2))).trans (mul_le_mul_of_nonneg_left
        (sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _))
      simp [gRow]
    have h₂ : ‖A j-p‖^2 ≤ d*C j.1 := by
      refine (along_axis hi₂ hj₂ (fun y => A (j.1,y))).trans (mul_le_mul_of_nonneg_left
        (sum_le_sum fun y _ => ?_) (Nat.cast_nonneg _))
      simp [gRow]
    have h := norm_sq_sum_le (A j-p) (p-A i)
    rw [sub_add_sub_cancel] at h
    linarith only [h,h₁,h₂]
  have hR : ∑ i ∈ tile o d, R i.2 = d*G (tile o d) A := by
    rw [tile,sum_product]
    change ∑ _ ∈ axis o.1 d, ∑ y ∈ axis o.2 d, R y = _
    rw [sum_const,axis_card,nsmul_eq_mul,G,sum_product,sum_comm (s := axis o.1 d)]
  have hC : ∑ j ∈ tile o d, C j.1 = d*G (tile o d) A := by
    rw [tile,sum_product]
    simp only [sum_const,axis_card,nsmul_eq_mul,← mul_sum,G,sum_product,C]
  refine (sum_le_sum fun i hi => sum_le_sum (pair i hi)).trans_eq ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,tile_card,nsmul_eq_mul,Nat.cast_pow,hR,hC]
  ring

lemma tile_variance (A : Site → Plane) (o : Site) {d : ℕ} (hd : 0 < d) :
    let s := tile o d
    (∑ i ∈ s, ‖A i-av s A‖^2) ≤ 4*(d:ℝ)^2 * G s A := by
  intro s
  have hs : s.Nonempty := card_pos.mp (by rw [show s = _ from rfl,tile_card]; positivity)
  have h (i : Site) : (d:ℝ)^2 * ‖A i-av s A‖^2 ≤ ∑ j ∈ s, ‖A j-A i‖^2 := by
    rw [norm_sub_rev,← Nat.cast_pow,← tile_card o]
    exact av_bound hs A _
  have hh := (sum_le_sum (s := s) fun i _ => h i).trans (tile_pairs A o d)
  rw [← mul_sum] at hh
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)^2 by positivity)
  exact hh.trans_eq (by unfold s; ring)

end LJ.Exp.Atlas.Pressure
