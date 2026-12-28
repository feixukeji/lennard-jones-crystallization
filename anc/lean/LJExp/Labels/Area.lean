import LJExp.Labels.Mesh
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Edge control without a rigidity theorem

For a displacement zero on the fixed particles the sum of signed areas
vanishes. Reversal cancels the directed edges; the face relation replaces
each rim by the next directed edge. No global chart is required.
-/

open Function
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels
open LJ LJ.Local

variable {ι : Type} {K : ι → Prop}

def edge (f : Flip ι) (d : ι → Plane) (z : Flag ι) := d (f z).1 - d z.1

def diff (f : Flip ι) (d : ι → Plane) (z : Flag ι) :=
  edge f d (turn 1 z) - rot6 (edge f d z)

def Locked (K : ι → Prop) (d : ι → Plane) := ∀ i, K i → d i = 0

lemma Mesh.inactive (g : Mesh K) {z : Flag ι} (hz : ¬active K g.f z.1) :
    K z.1 ∧ K (g.f z).1 := by
  refine ⟨by_contra fun h => hz (Or.inl h), by_contra fun h => ?_⟩
  apply hz
  refine Or.inr ⟨(g.f z).1,(g.f z).2,h,?_⟩
  exact congrArg Prod.fst (g.rev z)

abbrev DefSpace (ι : Type) := PiLp 2 (fun _ : Flag ι => Plane)

def residual (g : Mesh K) : (ι → Plane) →ₗ[ℝ] DefSpace ι where
  toFun d := WithLp.toLp 2 fun z => if active K g.f z.1 then diff g.f d z else 0
  map_add' x y := by
    apply PiLp.ext
    intro z
    simp only [PiLp.add_apply]
    split
    · simp only [diff,edge,Pi.add_apply,map_add,map_sub]; abel
    · simp
  map_smul' a x := by
    apply PiLp.ext
    intro z
    simp only [PiLp.smul_apply, RingHom.id_apply]
    split
    · simp only [diff,edge,Pi.smul_apply,← smul_sub,map_smul]
    · simp

lemma residual_apply (g : Mesh K) (d : ι → Plane) (z : Flag ι) :
    residual g d z = if active K g.f z.1 then diff g.f d z else 0 := rfl

lemma residual_locked (g : Mesh K) {d : ι → Plane} (hd : Locked K d) (z : Flag ι) :
    residual g d z = diff g.f d z := by
  rw [residual_apply]
  split
  · rfl
  · rename_i h
    have h' := g.inactive (z := turn 1 z) h
    obtain ⟨h0,h1⟩ := g.inactive (z := z) h
    simp [diff, edge, hd _ h0, hd _ h1, hd _ h'.2]

variable [Fintype ι]

theorem area_zero (g : Mesh K) {d : ι → Plane} (hd : Locked K d) :
    ∑ z, cross (edge g.f d z) (edge g.f d (turn 1 z)) = 0 := by
  let A := fun z : Flag ι => cross (d z.1) (d (g.f z).1)
  have hr (z : Flag ι) : A (g.f z) = - A z := by
    unfold A; rw [g.rev]; simp only [cross]; ring
  have h0 : ∑ z, A z = 0 := by
    have h := Equiv.sum_comp g.f A
    simp only [hr, Finset.sum_neg_distrib] at h
    linarith
  let r := g.f.trans (turn (-1))
  have hh (z) : cross (d (g.f z).1) (d (g.f (turn 1 z)).1) = A (r z) := by
    change _ = cross (d (g.f z).1) (d (g.f (turn (-1) (g.f z))).1)
    by_cases hz : active K g.f z.1
    · rw [g.tri z hz]; rfl
    · rw [hd _ (g.inactive (z := z) hz).2]; simp [cross]
  have eq (z) : cross (edge g.f d z) (edge g.f d (turn 1 z)) =
      A z + A (r z) - A (turn 1 z) := by
    rw [← hh]
    simp only [A, edge, turn_base, cross, PiLp.sub_apply]
    ring
  simp only [eq,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [Equiv.sum_comp r A, Equiv.sum_comp (turn 1) A,h0]; ring

lemma residual_sq (g : Mesh K) (d : ι → Plane) : ‖residual g d‖^2 = ∑ z, ‖residual g d z‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ _

lemma edge_energy (g : Mesh K) {d : ι → Plane} (hd : Locked K d) :
    ∑ z, ‖edge g.f d z‖^2 ≤ 2 * ‖residual g d‖^2 := by
  have h (z) : ‖edge g.f d z‖^2 ≤ 2 * ‖residual g d z‖^2 +
      2 * √3 * cross (edge g.f d z) (edge g.f d (turn 1 z)) := by
    rw [residual_locked g hd,diff]
    generalize edge g.f d z = u
    generalize edge g.f d (turn 1 z) = v
    rw [norm_sub_sq_real,rot6.norm_map,inner_rot6]
    linarith [norm_sub_sq_real u v,sq_nonneg ‖u-v‖,sq_nonneg ‖v‖]
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun z _ => h z
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, area_zero g hd,
    mul_zero, add_zero, ← residual_sq] at h1
  exact h1

lemma edge_single (g : Mesh K) {d : ι → Plane} (hd : Locked K d) (z : Flag ι) (i : Fin 2) :
    |edge g.f d z i| ≤ 2 * ‖residual g d‖ := by
  rw [← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le _ _).trans (le_of_sq_le_sq ?_ (by positivity))
  have h1 := Finset.single_le_sum (f := fun z => ‖edge g.f d z‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ z)
  linarith [edge_energy g hd,sq_nonneg ‖residual g d‖]

end LJ.Exp.Labels
