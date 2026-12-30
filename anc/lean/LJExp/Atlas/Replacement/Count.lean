import LJExp.Atlas.Replacement.Patch

/-! # Counting flag centres at the scale of a pin

At a fixed scale we average over all possible translations within a
square, using the permutation of flags in each direction. This gives
an exact cover without choosing a mesh of disjoint physical squares.
-/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Replacement
open LJ Deformation Vibration
open Labels (Flag Stars)
open LJ.Low (Site)

variable {I : Type} [Fintype I] {K P : I → Prop} {y : I → Plane} {A r n q : ℝ} {j M : ℕ}

def nearPin (K : I → Prop) (y : I → Plane) (r : ℝ) :=
  univ.filter (fun z : Labels.Flag I => ¬deep K y z.1 r)

lemma nearPin_card (K : I → Prop) (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hr : 0 ≤ r) :
    ((nearPin K y r).card:ℝ) ≤ 6 * Labels.kCount K * (1+4*r)^2 := by
  let T := univ.filter (fun i => ¬deep K y i r)
  have h₀ := aLJ_pos
  have h := Exp.Finite.pack_union T y (half_pos h₀)
    (fun i _ j _ => hs i j) (mul_nonneg hr h₀.le) (pinsOf K) y (by
      intro i hi
      have he := (mem_filter.mp hi).2
      unfold deep at he
      push Not at he
      obtain ⟨j,hj,hk⟩ := he
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,hk⟩,by rw [norm_sub_rev]; exact hj⟩)
  have he : (pinsOf K).card = Labels.kCount K := by rw [Labels.kCount,Fintype.card_subtype]; rfl
  rw [he,show 2*(r*aLJ)/(aLJ/2) = 4*r by field_simp; ring] at h
  have e : nearPin K y r = T ×ˢ (univ : Finset (Fin 6)) := by
    ext z; simp [nearPin,T]
  rw [e,card_product,card_univ,Fintype.card_fin,Nat.cast_mul]
  push_cast; linarith only [h]

def pinPrice (A : ℝ) := 6*(1+4*A)^2

lemma pin_card (K : I → Prop) (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
    (hA : 0 ≤ A) (hr : 1 ≤ r) :
    ((nearPin K y (A*r)).card:ℝ) ≤ pinPrice A * Labels.kCount K * r^2 := by
  have hr' := zero_le_one.trans hr
  refine (nearPin_card K hs (mul_nonneg hA hr')).trans ?_
  have h : 1+4*(A*r) ≤ (1+4*A)*r := by linarith
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
    (show 0 ≤ 6*(Labels.kCount K:ℝ) by positivity)).trans_eq (by unfold pinPrice; ring)

def nearWeight (K : I → Prop) (y : I → Plane) (A n : ℝ) (z : Flag I) (v : NZ) :=
  if deep K y z.1 (A*Vibration.rad v) then 0 else Vibration.wt n v

omit [Fintype I] in
lemma nearWeight_nn (K : I → Prop) (y : I → Plane) (A n : ℝ) (z : Flag I) (v : NZ) :
    0 ≤ nearWeight K y A n z v := by
  unfold nearWeight; split; exact le_rfl; exact (wt_pos _ _).le

lemma nearWeight_sum (K : I → Prop) (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
    (hA : 0 ≤ A) (hn : 2 < n) (M : ℕ) :
    ∑ z, ∑ v ∈ cut M, nearWeight K y A n z v ≤
      pinPrice A * Labels.kCount K * weightSum n := by
  let C := pinPrice A * Labels.kCount K
  have hC : 0 ≤ C := by unfold C pinPrice; positivity
  have h (v : NZ) : ∑ z, nearWeight K y A n z v ≤ C*Vibration.rad v^(-n) := by
    have e : ∑ z, nearWeight K y A n z v =
        ∑ _ ∈ nearPin K y (A*Vibration.rad v), Vibration.wt n v := by
      rw [nearPin,sum_filter]
      exact sum_congr rfl fun z _ => by simp [nearWeight]
    rw [e,sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (pin_card K hs hA (rad_one v)) (wt_pos n v).le).trans_eq ?_
    have := rad_pos v
    unfold Vibration.wt C
    field_simp
  rw [sum_comm]
  refine (sum_le_sum fun v _ => h v).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hh := (summable_rad hn).sum_le_tsum (cut M)
    (fun v _ => Real.rpow_nonneg (rad_pos v).le _)
  unfold weightSum
  linarith only [hh,show 0 ≤ ∑' v : NZ, Vibration.rad v^(-n) from
    tsum_nonneg fun v => Real.rpow_nonneg (rad_pos v).le _]

def band (K : I → Prop) (y : I → Plane) (A : ℝ) (j : ℕ) (z : Flag I) :=
  deep K y z.1 (A*j) ∧ ¬deep K y z.1 (2*A*j)

def group (s : Stars P q y) (K : I → Prop) (A : ℝ) (j : ℕ) (z : Flag I) :=
  ((Gap.box j) ×ˢ cut j).filter fun i => band K y A j (Gap.move s i.1 z)

variable (s : Stars P q y) {z : Flag I}

omit [Fintype I] in
lemma group_inside (hm : j ≤ M) (K : I → Prop) (A : ℝ) (z : Flag I) :
    inside M (2*j) (group s K A j z) := by
  intro i hi
  obtain ⟨ha,hv⟩ := mem_product.mp (mem_filter.mp hi).1
  exact ⟨Pressure.mono_box (by omega) ha,Pressure.mono_box (by omega)
    (Pressure.add_box ha (Gap.box_cut hv)),mem_cut.mpr ((mem_cut.mp hv).trans (by gcongr))⟩

lemma group_depth (h : (group s K A j z).Nonempty) :
    deep K y z.1 ((A-4)*j) ∧ z ∈ nearPin K y ((2*A+4)*j) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨hi,h₀,h₁⟩ := mem_filter.mp hi
  have hd : length y z.1 (Gap.move s i.1 z).1 ≤ 4*j := by
    refine (length_move s _ z).trans ?_
    linarith only [Nat.cast_le (α := ℝ) |>.mpr (Pressure.hd_box (mem_product.mp hi).1),
      show (((2*j:ℕ):ℝ)) = 2*j by push_cast; rfl]
  have he := (div_le_iff₀ aLJ_pos).mp hd
  constructor
  · apply h₀.step
    rw [norm_sub_rev]
    linarith only [he]
  refine mem_filter.mpr ⟨mem_univ _,fun g => h₁ (g.step ?_)⟩
  linarith only [he]

lemma count_box (j : ℕ) : (j:ℝ)^2 ≤ (Gap.box j).card := by
  have h : Pressure.tile (0,0) j ⊆ Gap.box j := by
    intro i hi
    simp only [Pressure.tile,mem_product,Pressure.axis,mem_Ico,zero_add] at hi
    rw [Gap.mem_box]
    omega
  have he := card_le_card h
  rw [Pressure.tile_card] at he
  exact_mod_cast he

lemma group_sum (K : I → Prop) (A : ℝ) (j : ℕ) (f : Flag I → NZ → ℝ) :
    (∑ z, ∑ i ∈ group s K A j z, f (Gap.move s i.1 z) i.2) =
      (Gap.box j).card * ∑ z, ∑ v ∈ cut j, if band K y A j z then f z v else 0 := by
  simp only [group,sum_filter,sum_product]
  rw [sum_comm]
  have he (a) : (∑ z, ∑ v ∈ cut j, if band K y A j (Gap.move s a z)
        then f (Gap.move s a z) v else 0) =
      ∑ z, ∑ v ∈ cut j, if band K y A j z then f z v else 0 :=
    Equiv.sum_comp (Gap.move s a) (fun z => ∑ v ∈ cut j, if band K y A j z then f z v else 0)
  simp only [he,sum_const,nsmul_eq_mul]

end LJ.Exp.Atlas.Replacement
