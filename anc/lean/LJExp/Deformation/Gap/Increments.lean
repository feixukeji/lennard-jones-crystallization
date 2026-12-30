import LJExp.Deformation.Gap.Charts

/-! # Summing displacements over flags

In the flag average each spoke occurs six times. Its area contribution
cancels, including at the interface with the locked sites.
-/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation.Gap
open LJ LJ.Low
open LJ.Local (eu cross)
open Labels (Flag Stars)

variable {I : Type} {y u : I → Plane} {P : I → Prop} {q : ℝ}

def inc (s : Stars P q y) (u : I → Plane) (z : Flag I) (v : Site) :=
  u (move s v z).1 - u z.1

lemma spoke_inc (s : Stars P q y) (u : I → Plane) (z : Flag I) (k : Fin 6) :
    inc s u z (eu k) = Labels.edge s.f u (Labels.turn k z) := by
  rw [inc,move_unit]; rfl

variable [Fintype I] (s : Stars P q y)

lemma edge_total (hu : Labels.Locked P u) :
    ∑ z, ‖Labels.edge s.f u z‖^2 = shortSq y u := by
  rw [Fintype.sum_prod_type,shortSq]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : Labels.active P s.f i
  · have h := s.fits i hi
    refine Fintype.sum_of_injective (Labels.nb s.f i)
      (Labels.relax h s.small).injective' _ _ ?_ ?_
    · intro j hj
      by_cases hji : j = i
      · simp [hji,short]
      exact ite_eq_right (fun hd => hj (h.cover j hji hd))
    intro k
    rw [short,ite_eq_left ((h.norm_le s.small k).trans (by linarith [aLJ_pos]))]
    rfl
  have h₁ : P i := by by_contra hn; exact hi (.inl hn)
  have h₂ (k) : Labels.edge s.f u (i,k) = 0 := by
    rw [Labels.edge,hu (s.f (i,k)).1 (s.mesh.inactive (z := (i,k)) hi).2]
    change 0 - u i = 0
    rw [hu _ h₁,sub_zero]
  have h₃ (j) : short y u i j = 0 := by
    unfold short
    split
    · rename_i hd
      have hj : P j := by
        by_contra he
        have hh := s.fits j (.inl he)
        obtain ⟨k,hk⟩ := hh.cover i (by rintro rfl; contradiction) (by rw [norm_sub_rev]; exact hd)
        exact hi (.inr ⟨j,k,he,hk⟩)
      rw [hu _ hj,hu _ h₁,sub_zero,norm_zero]; norm_num
    rfl
  simp [h₂,h₃]

lemma units_total (hu : Labels.Locked P u) :
    ∑ z, unitSq (inc s u z) = 6 * shortSq y u := by
  simp only [unitSq,spoke_inc]
  rw [sum_comm]
  have h (k : Fin 6) : ∑ z, ‖Labels.edge s.f u (Labels.turn k z)‖^2 = shortSq y u :=
    (Equiv.sum_comp (Labels.turn k) (fun z => ‖Labels.edge s.f u z‖^2)).trans (edge_total s hu)
  simp [h]

lemma wedge_total (hu : Labels.Locked P u) : ∑ z, wedge (inc s u z) = 0 := by
  simp only [wedge,spoke_inc]
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  let F := fun z => cross (Labels.edge s.f u z) (Labels.edge s.f u (Labels.turn 1 z))
  have h : ∑ z, F (Labels.turn k z) = 0 :=
    (Equiv.sum_comp (Labels.turn k) F).trans (Labels.area_zero s.mesh hu)
  simpa only [F,Labels.turn_turn] using h

def pathCost : List (Fin 6) → ℝ
  | [] => 0
  | _ :: l => 2 * (1 + pathCost l)

lemma walk_energy (hu : Labels.Locked P u) (l : List (Fin 6)) :
    ∑ z : Flag I, ‖u (walk s l z).1-u z.1‖^2 ≤ pathCost l * shortSq y u := by
  induction l with
  | nil => simp [walk,pathCost]
  | cons k l ih =>
    let A := fun z => u (walk s l z).1 - u z.1
    let B := fun z => Labels.edge s.f u (Labels.turn k (walk s l z))
    have hb : ∑ z, ‖B z‖^2 = shortSq y u :=
      (Equiv.sum_comp ((walk s l).trans (Labels.turn k))
        (fun z => ‖Labels.edge s.f u z‖^2)).trans (edge_total s hu)
    have h (z : Flag I) : ‖u (walk s (k::l) z).1 - u z.1‖^2 ≤ 2 * (‖B z‖^2 + ‖A z‖^2) := by
      have he : u (walk s (k::l) z).1 - u z.1 = B z - -A z := by
        change _ = (u (walk s (k::l) z).1-u (walk s l z).1) - -(u (walk s l z).1-u z.1)
        abel
      rw [he]
      simpa only [norm_neg] using Vibration.norm_sq_sub_le (B z) (-A z)
    refine (sum_le_sum (s := univ) fun z _ => h z).trans ?_
    rw [← mul_sum,sum_add_distrib,hb,pathCost]
    change (∑ z, ‖A z‖^2) ≤ _ at ih
    linarith only [ih]

lemma inc_energy (hu : Labels.Locked P u) (v : Site) :
    ∑ z, ‖inc s u z v‖^2 ≤ pathCost (path v) * shortSq y u := walk_energy s hu (path v)

lemma sum_base (F : I → ℝ) : ∑ z : Flag I, F z.1 = 6 * ∑ i, F i := by
  rw [Fintype.sum_prod_type]
  simp [mul_sum]

end LJ.Exp.Deformation.Gap
