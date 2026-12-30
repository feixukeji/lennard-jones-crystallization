import LJExp.Atlas.Commutation.Loops

/-! # Independence of transport from the lattice path

Append the same sequence of opposite steps to both paths. The resulting
walks close, and their common final permutation can be cancelled.
-/

open Function
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Deformation.Gap
open Labels (Flag Stars)
open LJ.Low (Site)

variable {I : Type} {P : I → Prop} {q : ℝ} {y : I → Plane}
  {z : Flag I} {N : ℕ} (s : Stars P q y)

namespace Commutation

lemma opposite (l : List (Fin 6)) : endpoint (l.map (· + 3)) = -endpoint l := by
  have he : ∀ k : Fin 6, Local.eu (k+3) = -Local.eu k := by decide
  induction l with
  | nil => simp [endpoint]
  | cons k l ih =>
    change Local.eu (k+3) + endpoint (l.map (· + 3)) = -(Local.eu k + endpoint l)
    rw [he,ih,neg_add]

lemma hd_add (v w : Site) : Local.hd (v+w) ≤ Local.hd v + Local.hd w := by
  have h₁ (z : Site) : z.1.natAbs ≤ Local.hd z := le_max_left _ _
  have h₂ (z : Site) : z.2.natAbs ≤ Local.hd z :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₃ (z : Site) : (z.1+z.2).natAbs ≤ Local.hd z :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine max_le ((Int.natAbs_add_le _ _).trans (Nat.add_le_add (h₁ v) (h₁ w)))
    (max_le ((Int.natAbs_add_le _ _).trans (Nat.add_le_add (h₂ v) (h₂ w))) ?_)
  rw [Prod.fst_add,Prod.snd_add,add_add_add_comm]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h₃ v) (h₃ w))

end Commutation

theorem path_independent (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
    (hq : q ≤ 1/10000) (hz : deep P y z.1 (20*N+20))
    {l t : List (Fin 6)} (hl : l.length ≤ N) (ht : t.length ≤ N)
    (heq : endpoint l = endpoint t) : walk s l z = walk s t z := by
  let r := t.map (· + 3)
  have hr : r.length ≤ N := by simpa [r] using ht
  have hd : deep P y z.1 (2*((2*N:ℕ):ℝ)+8) := hz.mono (by push_cast; linarith)
  have close (b : List (Fin 6)) (hb : b.length ≤ N) (he : endpoint b = endpoint t) :
      walk s r (walk s b z) = z := by
    rw [← walk_append]
    exact Commutation.closed s hs hq hd (by rw [List.length_append]; omega)
      (by rw [end_append,he,show endpoint r = -endpoint t from Commutation.opposite t,neg_add_cancel])
  exact (walk s r).injective ((close l hl heq).trans (close t ht rfl).symm)

theorem compose (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
    (hq : q ≤ 1/10000) (hz : deep P y z.1 (20*N+20))
    {v w : Site} (h : Local.hd v + Local.hd w ≤ N) :
    move s w (move s v z) = move s (v+w) z := by
  unfold move
  rw [← walk_append]
  refine path_independent s hs hq hz ?_ ((path_len _).trans ((Commutation.hd_add v w).trans h)) ?_
  · rw [List.length_append,add_comm]
    exact (Nat.add_le_add (path_len v) (path_len w)).trans h
  · rw [end_append,path_end,path_end,path_end,add_comm]

end LJ.Exp.Atlas
