import LJExp.Atlas.Pressure.Charts
import LJExp.Atlas.Pressure.Hessian

/-! # Changing the starting flag in a deep chart -/

open Finset
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Deformation Vibration
open Labels (Stars Flag)
open LJ.Low (Site)

variable {I : Type} {P K : I → Prop} {q R : ℝ} {y : I → Plane} {z : Flag I}
  {M N L : ℕ}

def spin : ℕ → Site → Site
  | 0 => id
  | k+1 => fun a => Gap.spin (spin k a)

def spinNZ : ℕ → NZ → NZ
  | 0 => id
  | k+1 => fun a => Gap.turn (spinNZ k a)

lemma spin_val (k : ℕ) (v : NZ) : (spinNZ k v).1 = spin k v.1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [spinNZ,spin,Gap.turn,ih]

lemma radius_spin (k : ℕ) (v : NZ) : Vibration.rad (spinNZ k v) = Vibration.rad v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [spinNZ,Gap.turn_rad,ih]

lemma spin_mem {v : NZ} (hv : v ∈ cut N) (k : ℕ) : spinNZ k v ∈ cut N := by
  rw [mem_cut,radius_spin]; exact mem_cut.mp hv

lemma sum_spin (N k : ℕ) (f : NZ → ℝ) :
    ∑ v ∈ cut N, f (spinNZ k v) = ∑ v ∈ cut N, f v := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => exact (ih (fun v => f (Gap.turn v))).trans (Gap.turn_sum N f)

lemma spin_unit (k a : Fin 6) : spin k.val (Local.eu a) = Local.eu (a+k) := by
  revert k a; decide

lemma spin_point (k : ℕ) (ℓ : ℝ) (a : Site) :
    triPoint ℓ (spin k a) = Local.rp k (triPoint ℓ a) := by
  have h (v : Site) : triPoint ℓ (Gap.spin v) = Local.rot6 (triPoint ℓ v) := by
    have h₃ : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Local.plane_ext
    · rw [Local.rot6_apply0]
      simp only [Gap.spin,triPoint,Int.cast_neg,Int.cast_add,Matrix.cons_val_zero,Matrix.cons_val_one]
      linear_combination ℓ * v.2 / 4 * h₃
    · rw [Local.rot6_apply1]
      simp only [Gap.spin,triPoint,Int.cast_neg,Int.cast_add,Matrix.cons_val_zero,Matrix.cons_val_one]
      ring
  induction k with
  | zero => rfl
  | succ k ih => rw [spin,h,ih]; rfl

lemma spin_add (k : ℕ) (a b : Site) : spin k (a+b) = spin k a + spin k b := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [spin,ih]; ext <;> simp [Gap.spin] <;> abel

lemma spin_zero (k : ℕ) : spin k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [spin,ih,Gap.spin]

lemma walk_turn (s : Stars P q y) (l : List (Fin 6)) (k : Fin 6) (z : Flag I) :
    Gap.walk s l (Labels.turn k z) = Labels.turn k (Gap.walk s (l.map (· + k)) z) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.map_cons,Gap.walk,Equiv.trans_apply,ih,Gap.roll,Labels.turn_turn]
    rw [add_comm k j,show 3-(j+k)+k = 3-j by abel]

lemma endpoint_turn (l : List (Fin 6)) (k : Fin 6) :
    Gap.endpoint (l.map (· + k)) = spin k.val (Gap.endpoint l) := by
  induction l with
  | nil => exact (spin_zero _).symm
  | cons a l ih =>
    change Local.eu (a+k) + Gap.endpoint (l.map (· + k)) = spin k.val (Local.eu a + Gap.endpoint l)
    rw [ih,spin_add,spin_unit]

lemma turned_move (s : Stars (Gap.far K y R) q y)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000) (hR : 0 ≤ R)
    (hz : deep K y z.1 (100*(3*L:ℕ)+40))
    (k : Fin 6) {a : Site} (ha : a ∈ Gap.box (2*L)) {v : NZ} (hv : v ∈ cut L) :
    Gap.move s v.1 (Labels.turn k (Gap.move s a z)) =
      Labels.turn k (Gap.move s (a+(spinNZ k v).1) z) := by
  let l := (Gap.path v.1).map (· + k)
  have h₁ : l.length ≤ 2*L := by simpa [l] using Gap.box_path (Gap.box_cut hv)
  have h₂ := Gap.box_path ha
  have h₃ := Gap.box_path (add_box ha (Gap.box_cut (spin_mem hv k)))
  have h₄ : deep (Gap.far K y R) y z.1 (20*((6*L:ℕ):ℝ)+20) :=
    (deep_far hR hz).mono (by push_cast; linarith)
  unfold Gap.move
  rw [walk_turn,← Gap.walk_append]
  apply congrArg (Labels.turn k)
  refine path_independent s hs hq h₄ (by rw [List.length_append]; unfold l at h₁; omega)
    (by omega) ?_
  rw [Gap.end_append,endpoint_turn,Gap.path_end,Gap.path_end,Gap.path_end,spin_val,add_comm]

lemma work_turn (m n : ℝ) (χ : ℝ → ℝ) {κ β ℓ : ℝ} (hχ : IsCutoff χ)
    (hk : 0 < κ) (hk' : κ ≤ 1/8) (hb : 0 < β) (hl : 0 < ℓ)
    (k : Fin 6) (v : NZ) (x d : Plane) :
    work m n χ κ β ℓ v (Local.rp (-k : Fin 6).val x) (Local.rp (-k : Fin 6).val d) =
      work m n χ κ β ℓ (spinNZ k v) x d := by
  let U := rotation (-k : Fin 6).val
  have hU (x : Plane) : U x = Local.rp (-k : Fin 6).val x := rotation_apply _ _
  have e : U (triPoint ℓ (spinNZ k v).1) = triPoint ℓ v.1 := by
    rw [hU,spin_val,spin_point]
    have h := Intrinsic.read_turn (fun _ : Unit => triPoint ℓ v.1) ((),-k) k
    simpa [Intrinsic.read,Labels.turn,Local.rp] using h.symm
  have he : bond m n χ κ β ℓ v ∘ U = bond m n χ κ β ℓ (spinNZ k v) := by
    funext a
    unfold bond
    rw [Function.comp_apply,← e,Pinned.frame]
  have hd := (bond_smooth m n hχ hk hk' hb hl v).differentiable (by norm_num) (U x)
  let A := U.toContinuousLinearEquiv.toContinuousLinearMap
  have hh : fderiv ℝ (bond m n χ κ β ℓ (spinNZ k v)) x =
      (fderiv ℝ (bond m n χ κ β ℓ v) (U x)).comp A := by
    rw [← he]
    exact (hd.hasFDerivAt.comp x (A.hasFDerivAt)).fderiv
  rw [work,work,hh,← hU,← hU]; rfl

end LJ.Exp.Atlas.Pressure
