import LJExp.Deformation.Gap.Reduction

/-! # The affine part of the edge symbol

Three successive rotations through sixty degrees suffice to compute the
second and fourth moments of every shell. This separates the determinant
term from the positive trace and norm terms.
-/

open Finset Filter Topology
noncomputable section
namespace LJ.Exp.Deformation.Gap
open LJ LJ.Low Vibration
open LJ.Local (eu cross)

def affine (A B : Plane) (v : Site) := (v.1:ℝ) • A + (v.2:ℝ) • B
def size (A B : Plane) := ‖A‖^2 + ‖B‖^2 - inner ℝ A B
def trace (A B : Plane) := √3 * A 0 + 2 * B 1 - A 1
def moment (A B : Plane) := trace A B ^ 2 + 2 * size A B - 2 * √3 * cross A B
def spin (v : Site) : Site := (-v.2,v.1+v.2)

lemma spin_ne {v : Site} (h : v ≠ 0) : spin v ≠ 0 := by
  intro he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp [spin] at h₁ h₂
  exact h (Prod.ext (by simp [h₁] at h₂; exact h₂) h₁)

def turn (v : NZ) : NZ := ⟨spin v.1,spin_ne v.2⟩

lemma turn_rad (v : NZ) : Vibration.rad (turn v) = Vibration.rad v := by
  apply (pow_left_inj₀ (rad_pos _).le (rad_pos _).le two_ne_zero).mp
  simp only [Vibration.rad,turn,spin,norm_triPoint_sq,hexNat_cast,Int.cast_neg,Int.cast_add]
  ring

lemma turn_sum (N : ℕ) (f : NZ → ℝ) :
    ∑ v ∈ cut N, f (turn v) = ∑ v ∈ cut N, f v := by
  have hback (v : NZ) : ((v.1.1+v.1.2,-v.1.1) : Site) ≠ 0 := by
    intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp at h₁ h₂
    exact v.2 (Prod.ext h₂ (by simp [h₂] at h₁; exact h₁))
  let back := fun v : NZ => (⟨_,hback v⟩ : NZ)
  have right (v) : turn (back v) = v := by ext <;> simp [turn,back,spin]
  refine sum_nbij' turn back ?_ ?_ ?_ (fun v _ => right v) (fun _ _ => rfl)
  · simp [turn_rad]
  · intro v hv
    rw [mem_cut,← turn_rad]
    rwa [right,← mem_cut]
  · intro v _
    ext <;> simp [turn,back,spin]

lemma size_nn (A B : Plane) : 0 ≤ size A B := by
  have h := sq_nonneg ‖A-B‖
  rw [norm_sub_sq_real] at h
  unfold size
  linarith [sq_nonneg ‖A‖,sq_nonneg ‖B‖]

def unitSq (F : Site → Plane) := ∑ i : Fin 6, ‖F (eu i)‖^2
def wedge (F : Site → Plane) := ∑ i : Fin 6, cross (F (eu i)) (F (eu (i+1)))

lemma unit_affine (A B : Plane) : unitSq (affine A B) = 4 * size A B := by
  simp only [unitSq,Fin.sum_univ_succ]
  norm_num [eu,affine,size,norm_two,inner_two,PiLp.add_apply,PiLp.smul_apply]
  ring

lemma wedge_affine (A B : Plane) : wedge (affine A B) = 6 * cross A B := by
  have h (i : Fin 6) : cross (affine A B (eu i)) (affine A B (eu (i+1))) = cross A B := by
    fin_cases i <;> norm_num [eu,affine,cross,PiLp.add_apply,PiLp.smul_apply] <;> ring
  simp [wedge,h]

private lemma lengths (v : NZ) (A B : Plane) :
    ‖affine A B v.1‖^2 + ‖affine A B (turn v).1‖^2 +
      ‖affine A B (turn (turn v)).1‖^2 = 2 * Vibration.rad v ^ 2 * size A B := by
  rw [Vibration.rad,norm_triPoint_sq,hexNat_cast]
  simp only [size,norm_two,inner_two,affine,turn,spin,Int.cast_neg,Int.cast_add,
    PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

private lemma projections (v : NZ) (A B : Plane) :
    4 * ((inner ℝ (triPoint 1 v.1) (affine A B v.1))^2 +
      (inner ℝ (triPoint 1 (turn v).1) (affine A B (turn v).1))^2 +
      (inner ℝ (triPoint 1 (turn (turn v)).1) (affine A B (turn (turn v)).1))^2) =
      (Vibration.rad v ^ 2)^2 * moment A B := by
  rw [Vibration.rad,norm_triPoint_sq,hexNat_cast]
  simp only [moment,trace,size,norm_two,inner_two,cross,affine,turn,spin,Int.cast_neg,Int.cast_add,
    PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,triPoint,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

private lemma power_eq (p : ℝ) (v : NZ) (x : Plane) :
    powerQ p v x = Vibration.rad v ^ (-p) * p *
      ((p+2) * (inner ℝ (triPoint 1 v.1) x)^2 / (Vibration.rad v ^ 2)^2 -
        ‖x‖^2 / Vibration.rad v ^ 2) := by
  have hr : 0 < ‖triPoint 1 v.1‖ := rad_pos v
  rw [powerQ,bf_pH,sq_rpow _ hr,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),div_pow]
  unfold Vibration.rad
  ring

private lemma power_orbit (p : ℝ) (v : NZ) (A B : Plane) :
    powerQ p v (affine A B v.1) + powerQ p (turn v) (affine A B (turn v).1) +
      powerQ p (turn (turn v)) (affine A B (turn (turn v)).1) =
    Vibration.rad v ^ (-p) * p * ((p+2)*moment A B/4 - 2*size A B) := by
  have hr := rad_pos v
  simp only [power_eq,turn_rad]
  have h₁ := lengths v A B
  have h₂ := projections v A B
  field_simp
  linear_combination p*(p+2)*h₂ - 4 * p * Vibration.rad v ^ 2 * h₁

def Zcut (N : ℕ) (p : ℝ) := ∑ v ∈ cut N, Vibration.rad v ^ (-p)

lemma power_affine (p : ℝ) (N : ℕ) (A B : Plane) :
    ∑ v ∈ cut N, powerQ p v (affine A B v.1) =
      p * Zcut N p / 12 * ((p+2)*moment A B - 8*size A B) := by
  have h := sum_congr (s₁ := cut N) rfl (fun v _ => power_orbit p v A B)
  simp only [sum_add_distrib,← sum_mul] at h
  let f := fun v : NZ => powerQ p v (affine A B v.1)
  rw [turn_sum N (fun v => f (turn v)), turn_sum N f] at h
  unfold Zcut
  linarith only [h]

end LJ.Exp.Deformation.Gap
