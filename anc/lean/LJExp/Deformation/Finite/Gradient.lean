import LJExp.Deformation.Finite.Embed

/-! # Cost of zero extension across the holes of a finite lattice piece -/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation
open LJ Vibration Pinned

lemma gradCost_nonneg {N : ℕ} (z : Fin N → Low.Site) (p : Fin N → Plane) :
    0 ≤ gradCost z p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity

namespace Piece
variable {I : Type} {M N R : ℕ} [NeZero M] {z : Fin N → Low.Site}
  {e : I ↪ Fin N} {p : Fin N → Plane}

def nearPair (Q : Tor M → Prop) (u : Tor M → Plane) (v : NZ) (i : Tor M) :=
  if Q i ∧ Q (i + offset M v.1) then
    if Vibration.rad v = 1 then ‖diff u v.1 i‖^2 else 0
  else 0

omit [NeZero M] in
lemma nearPair_nonneg (Q : Tor M → Prop) (u : Tor M → Plane) (v : NZ) (i : Tor M) :
    0 ≤ nearPair Q u v i := by unfold nearPair; split_ifs <;> positivity

lemma gradCost_eq (hz : Function.Injective z) (hfit : fits M z) (p : Fin N → Plane) :
    gradCost z p = ∑ v ∈ cut M, ∑ i, nearPair (occupied M z) (lift M z p) v i := by
  let F := fun v i j => if ‖triPoint 1 v‖ = 1 then ‖lift M z p j - lift M z p i‖^2 else (0:ℝ)
  rw [sum_comm (s := cut M)]
  refine Eq.trans ?_ (reindex hz hfit F).symm
  rw [gradCost, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_erase_eq_sub (mem_univ i)]
  simp [F, lift_addr (addr_inj hz hfit)]

lemma gradCost_le (hz : Function.Injective z) (hfit : fits M z) (p : Fin N → Plane) :
    gradCost z p ≤ weightSum 3 * gradSq (lift M z p) := by
  rw [gradCost_eq hz hfit]
  refine le_trans ?_ (weighted_le (by norm_num : (2:ℝ) < 3) (cut M) _)
  refine sum_le_sum fun v _ => sum_le_sum fun i _ => ?_
  have h := wt_pos 3 v
  unfold nearPair
  split_ifs with _ hv
  · simp [Vibration.wt,hv]
  all_goals positivity

omit [NeZero M] in
lemma lifted_pin (ha : Function.Injective (addr M z))
    (hp : ∀ i, i ∉ Set.range e → ‖p i‖ ≤ 1) (i : Tor M) (hi : ¬active M z e i) :
    ‖lift M z p i‖^2 ≤ pin (active M z e) (occupied M z) i := by
  by_cases h : occupied M z i
  · unfold pin
    rw [ite_eq_left ⟨h,hi⟩]
    obtain ⟨j,rfl⟩ := h
    rw [lift_addr ha]
    have hj : j ∉ Set.range e := by rintro ⟨k,rfl⟩; exact hi ⟨k,rfl⟩
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hp j hj) 2
  · simp [pin,h,lift_hole p h]

lemma pinCost_le [Fintype I] (ha : Function.Injective (addr M z))
    (hp : ∀ i, i ∉ Set.range e → ‖p i‖ ≤ 1) :
    pinCost (active M z e) (lift M z p) ≤ (N:ℝ) - Fintype.card I := by
  rw [← pin_count e ha, pinCost]
  refine sum_le_sum fun i _ => ?_
  split
  · unfold pin; split <;> norm_num
  · exact lifted_pin ha hp i ‹_›

lemma unit_mem (hR : 4 ≤ R) {v : NZ} (hv : Vibration.rad v = 1) : v ∈ cut R := by
  rw [mem_cut, hv]
  linarith [show (4:ℝ) ≤ R by exact_mod_cast hR]

lemma dir_one {v : NZ} (hv : v.1 = (1,0) ∨ v.1 = (0,1) ∨ v.1 = (1,-1)) :
    Vibration.rad v = 1 := by
  apply (pow_left_inj₀ (rad_pos v).le zero_le_one two_ne_zero).mp
  rw [Vibration.rad,norm_triPoint_sq,hexNat_cast]
  rcases hv with h|h|h <;> rw [h] <;> norm_num

omit [NeZero M] in
lemma no_free_hole {P Q : Tor M → Prop} (hPQ : ∀ i, P i → Q i) (hc : collar P Q R)
    {v : NZ} (hv : v ∈ cut R) {i : Tor M} (h : ¬(Q i ∧ Q (i+offset M v.1))) :
    ¬ P i ∧ ¬ P (i+offset M v.1) := by
  have hi : ¬P i := fun hi => h ⟨hPQ _ hi,hc v hv i hi⟩
  exact ⟨hi,fun hj => h (collar_both P Q hPQ hc v hv i (fun e => hi (e.mpr hj)))⟩

lemma grad_lift [Fintype I] (hz : Function.Injective z) (hfit : fits M z)
    (hM : 4 ≤ M) (hR : 4 ≤ R) (hf : filled R z e)
    (hp : ∀ i, i ∉ Set.range e → ‖p i‖ ≤ 1) :
    gradSq (lift M z p) ≤ 2 * gradCost z p + 8 * ((N:ℝ) - Fintype.card I) := by
  let P := active M z e
  let Q := occupied M z
  let u := lift M z p
  have ha := addr_inj hz hfit
  have h (v : NZ) (hv : Vibration.rad v = 1) :
      ∑ i, ‖diff u v.1 i‖^2 ≤ gradCost z p + 4 * ((N:ℝ) - Fintype.card I) := by
    have hc : (∑ i, nearPair Q u v i) ≤ gradCost z p := by
      rw [gradCost_eq hz hfit]
      exact single_le_sum (f := fun v => ∑ i, nearPair Q u v i)
        (fun _ _ => sum_nonneg fun _ _ => nearPair_nonneg _ _ _ _) (unit_mem hM hv)
    have ht : ∑ i, pin P Q (i+offset M v.1) = ∑ i, pin P Q i :=
      Equiv.sum_comp (Equiv.addRight _) _
    have hs (i) : ‖diff u v.1 i‖^2 ≤ nearPair Q u v i +
        2 * (pin P Q (i+offset M v.1) + pin P Q i) := by
      by_cases hi : Q i ∧ Q (i+offset M v.1)
      · unfold nearPair
        rw [ite_eq_left hi,ite_eq_left hv]
        apply le_add_of_nonneg_right
        unfold pin
        split_ifs <;> norm_num
      obtain ⟨hi',hj'⟩ := no_free_hole (active_occupied M z e) (filled_collar M hf)
        (unit_mem hR hv) hi
      unfold nearPair
      rw [ite_eq_right hi,zero_add]
      exact (norm_sq_sub_le _ _).trans (mul_le_mul_of_nonneg_left
        (add_le_add (lifted_pin ha hp _ hj') (lifted_pin ha hp _ hi')) (by norm_num))
    refine (sum_le_sum (s := univ) (fun i _ => hs i)).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ht, ← pin_count e ha]
    exact add_le_add hc (le_of_eq (by change 2 * ((∑ i, pin P Q i) + _) = 4 * ∑ i, pin P Q i; ring))
  exact (add_le_add (h ⟨(1,0),by simp⟩ (dir_one (.inl rfl)))
    (h ⟨(0,1),by simp⟩ (dir_one (.inr (.inl rfl))))).trans_eq (by ring)

end Piece
end LJ.Exp.Deformation
