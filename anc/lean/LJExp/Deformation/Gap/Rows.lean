import LJExp.Deformation.Gap.Coefficients

/-! # Averaging the physical Hessian in moving lattice frames -/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation.Gap
open LJ LJ.Low Vibration
open Labels (Flag near)

variable {J M N : ℕ} [NeZero M] {u Y : Fin J → Plane} {K : Fin J → Prop}
  {q ε ℓ m n a ξ : ℝ} {s : System K (Gen.resc ℓ Y) q (depth M N)}

def row (m n ℓ : ℝ) (N : ℕ) (Y u : Fin J → Plane) (i : Fin J) :=
  ∑ j ∈ univ.erase i, if ‖Y j-Y i‖/ℓ ≤ (N:ℝ)/4 then quad m n (Y j-Y i) (u j-u i) else 0

def rowNorm {I : Type} (N : ℕ) (u : I → Plane) {P : I → Prop} {y : I → Plane}
    (s : Labels.Stars P q y) (b : Flag I) := ∑ v ∈ cut N, ‖inc s u b v.1‖^2

def ampCost (N : ℕ) := ∑ v ∈ cut N, pathCost (path v.1)

lemma ampCost_nn (N : ℕ) : 0 ≤ ampCost N := by
  have h (l : List (Fin 6)) : 0 ≤ pathCost l := by
    induction l with
    | nil => exact le_rfl
    | cons _ _ ih => rw [pathCost]; positivity
  exact sum_nonneg fun _ _ => h _

lemma rotate_close (U : Rotation) {i j : Fin J} {v : Site}
    (h : ‖Gen.resc ℓ Y j - Gen.resc ℓ Y i - U (Local.ev v)‖ ≤ 2*ε*aLJ) :
    ‖ℓ⁻¹ • U.symm (Y j - Y i) - triPoint 1 v‖ ≤ 2*ε := by
  have ha := aLJ_pos
  apply le_of_mul_le_mul_right _ ha
  rw [mul_comm _ aLJ, ← Real.norm_of_nonneg ha.le,← norm_smul,← U.norm_map,smul_sub,
    smul_smul,map_sub,map_smul,U.apply_symm_apply,← Local.triPoint_smul,← div_eq_mul_inv]
  simpa only [Gen.resc,← smul_sub,Real.norm_of_nonneg ha.le] using! h

lemma row_compare (hl : 0 < ℓ) (hN : 4 ≤ N) (he : ε ≤ 1/10) (hc : clear N ε)
    (hv : ∀ v ∈ cut N, ∀ w : Plane, ‖w-triPoint 1 v.1‖ ≤ 2*ε → ∀ d : Plane,
      |Q m n a v d - quad m n (ℓ • w) d| ≤ ξ * ‖d‖^2)
    (hu : Labels.Locked K u) (z : Labels.Flag (Fin J)) (U : Rotation)
    (ha : near (Gen.resc ℓ Y) K (4*depth M N) z.1 → aligned s z U ε) (i : Tor M) :
    let b := root s i z
    elastic m n a N (U.symm ∘ inc s u b) ≤ row m n ℓ N Y u b.1 + ξ * rowNorm N u s b := by
  intro b
  let y := Gen.resc ℓ Y
  by_cases hn : near y K (4*depth M N) z.1
  · have h := ha hn
    have hr : row m n ℓ N Y u b.1 =
        ∑ v ∈ cut N, quad m n (Y (move s v.1 b).1-Y b.1) (inc s u b v.1) := by
      have h₁ := reindex_row h he hN hc i (fun j => quad m n (Y j-Y b.1) (u j-u b.1))
      simp only [length_eq hl] at h₁
      exact h₁.symm
    rw [hr,rowNorm,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun v hv' => ?_
    let j := (move s v.1 b).1
    have h₁ := rotate_close U (close_move h hN i (enlarged hv')).1
    have h₂ := hv v hv' _ h₁ (U.symm (inc s u b v.1))
    rw [smul_inv_smul₀ hl.ne',quad_rotate,U.symm.norm_map] at h₂
    exact sub_le_iff_le_add'.mp (abs_le.mp h₂).2
  · have hi : (path (anchor i)).length ≤ depth M N :=
      (anchor_len i).trans (by unfold depth; omega)
    have hi' : u b.1 = 0 := far_zero s hu hn hi
    have hv₀ (v : NZ) (hv' : v ∈ cut N) : inc s u b v.1 = 0 := by
      have h₁ := far_zero s hu hn (l := path v.1 ++ path (anchor i)) (by
        rw [List.length_append,depth]
        have := box_path (box_cut hv')
        have := anchor_len i
        omega)
      rw [walk_append] at h₁
      exact sub_eq_zero.mpr (h₁.trans hi'.symm)
    have hr : row m n ℓ N Y u b.1 = 0 := by
      refine sum_eq_zero fun j _ => ?_
      split
      · rename_i hj
        rw [← length_eq hl] at hj
        have ht : (N:ℝ)/4 ≤ depth M N := by unfold depth; push_cast; linarith
        have hj' := far_locked s hu hn hi ((div_le_iff₀ aLJ_pos).mp (hj.trans ht))
        simp [hj',hi',quad,bf_eq]
      rfl
    have hel : elastic m n a N (U.symm ∘ inc s u b) = 0 :=
      sum_eq_zero fun v hv' => by simp [hv₀ v hv',Q,bf_eq]
    have hnorm : rowNorm N u s b = 0 :=
      sum_eq_zero fun v hv' => by simp [hv₀ v hv']
    rw [hel,hr,hnorm,mul_zero,add_zero]

lemma rotate_wedge (U : Rotation) (hU : positive U) (F : Site → Plane) :
    wedge (U.symm ∘ F) = wedge F := by
  have h (x y : Plane) : Local.cross (U.symm x) (U.symm y) = Local.cross x y := by
    rw [← hU,U.apply_symm_apply,U.apply_symm_apply]
  simp only [wedge,Function.comp_apply,h]

lemma rotate_unit (U : Rotation) (F : Site → Plane) : unitSq (U.symm ∘ F) = unitSq F := by
  simp only [unitSq,Function.comp_apply,U.symm.norm_map]

theorem rows (hl : 0 < ℓ) (hN : 4 ≤ N) (he : ε ≤ 1/10) (hc : clear N ε)
    (hξ : 0 < ξ) (c : ℝ)
    (hv : ∀ v ∈ cut N, ∀ w : Plane, ‖w-triPoint 1 v.1‖ ≤ 2*ε → ∀ d : Plane,
      |Q m n a v d - quad m n (ℓ • w) d| ≤ ξ * ‖d‖^2)
    (hu : Labels.Locked K u) (U : Labels.Flag (Fin J) → Rotation)
    (hU : ∀ z, positive (U z))
    (ha : ∀ z : Labels.Flag (Fin J), near (Gen.resc ℓ Y) K (4*depth M N) z.1 → aligned s z (U z) ε)
    (i : Tor M) :
    (∑ z, augmented m n a N c (atSite (patch s u (U z) z) i)) ≤
      6 * finiteForm m n ℓ (N/4) Y u + (ξ * ampCost N - 6*c) * shortSq (Gen.resc ℓ Y) u := by
  let y := Gen.resc ℓ Y
  let F := fun b : Labels.Flag (Fin J) => row m n ℓ N Y u b.1 + ξ * rowNorm N u s b +
    areaCoeff m n a N * wedge (inc s u b) - c * unitSq (inc s u b)
  have hu' : Labels.Locked (far K y (8*depth M N)) u := locked_far hu
  have h (z) : augmented m n a N c (atSite (patch s u (U z) z) i) ≤ F (root s i z) := by
    change augmented m n a N c ((U z).symm ∘ inc s u (root s i z)) ≤ _
    rw [augmented,rotate_wedge _ (hU z),rotate_unit]
    exact sub_le_sub (add_le_add_left (row_compare hl hN he hc hv hu z _ (ha z) i) _) le_rfl
  have h₁ : (∑ b, rowNorm N u s b) ≤ ampCost N * shortSq y u := by
    unfold rowNorm ampCost
    rw [sum_comm,sum_mul]
    exact sum_le_sum fun v _ => inc_energy s hu' v.1
  refine (sum_le_sum (s := univ) fun z _ => h z).trans ?_
  rw [Equiv.sum_comp (root s i) F]
  unfold F
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    wedge_total s hu', units_total s hu',sum_base (row m n ℓ N Y u)]
  change 6 * finiteForm m n ℓ (N/4) Y u + ξ * (∑ b, rowNorm N u s b) +
    areaCoeff m n a N * 0 - c * (6 * shortSq y u) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h₁ hξ.le]

end LJ.Exp.Deformation.Gap
