import LJExp.Atlas.Class
import LJExp.Atlas.Pressure.Fold
import LJExp.Atlas.Pressure.Square

/-! # The local gradient and the reflected field

The reflected copy is used twice: to estimate all local increments
at once and to test the rotation forces in the gradient metric.
-/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Replacement
open LJ Deformation Vibration
open LJ.Low (Site)
open Pressure (folding fold_mem foldAxis axis_step fold_sum G gRow G_nn gRow_nn)

variable {M N L : ℕ} [NeZero M]

def folded (M : ℕ) [NeZero M] (L : ℕ) (A : Site → Plane) (i : Tor M) := A (folding L i)

lemma sum_fold (hm : M = 4*L) (g : Site → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ i : Tor M, g (folding L i) ≤ 4*∑ a ∈ Gap.box L, g a := by
  have h₀ : (0:Site) ∈ Gap.box L := by simp [Gap.mem_box]
  let f := fun v : Site => if h : v ∈ Gap.box L then (⟨v,h⟩ : ↥(Gap.box L)) else ⟨0,h₀⟩
  have he (v : Site) (hv : v ∈ Gap.box L) : (f v).1 = v := by simp [f,hv]
  have hin : Set.InjOn f (Gap.box L) :=
    fun i hi j hj h => (he i hi).symm.trans ((congrArg Subtype.val h).trans (he j hj))
  have h := fold_sum hm f hin (fun a => g a.1) (fun _ => hg _)
  simp only [he _ (fold_mem hm _)] at h
  exact h.trans_eq (by rw [← sum_attach (Gap.box L) g]; rfl)

lemma fold_edge (hm : M = 4*L) (i : Tor M) (d : Site) (hd : d = (1,0) ∨ d = (0,1)) :
    folding L (i+offset M d) = folding L i + d ∨ folding L i = folding L (i+offset M d)+d := by
  rcases hd with rfl|rfl
  · rcases axis_step hm i.1 with h|h
    · exact .inl (by ext <;> simp [folding,offset,h])
    · exact .inr (by ext <;> simp [folding,offset,h])
  · rcases axis_step hm i.2 with h|h
    · exact .inl (by ext <;> simp [folding,offset,h])
    · exact .inr (by ext <;> simp [folding,offset,h])

theorem fold_energy (hm : M = 4*L) (A : Site → Plane) :
    gradSq (folded M L A) ≤ 16*G (Gap.box L) A := by
  let g := fun i : Tor M => gRow A (folding L i)
  have h₁ : ∑ i, g i ≤ 4*G (Gap.box L) A := sum_fold hm _ (gRow_nn A)
  have h (d : Site) (hd : d = (1,0) ∨ d = (0,1)) :
      ∑ i, ‖diff (folded M L A) d i‖^2 ≤ 8*G (Gap.box L) A := by
    have e : ∑ i, g (i+offset M d) = ∑ i, g i := Equiv.sum_comp (Equiv.addRight _) g
    refine le_trans (b := ∑ i, (g i+g (i+offset M d))) (sum_le_sum fun i _ => ?_) ?_
    · have hi (j) : 0 ≤ g j := gRow_nn _ _
      have hu (v) : ‖A (v+d) - A v‖^2 ≤ gRow A v := by
        rcases hd with rfl|rfl
        · exact le_add_of_nonneg_right (sq_nonneg _)
        exact le_add_of_nonneg_left (sq_nonneg _)
      rw [diff,folded,folded]
      rcases fold_edge hm i d hd with hv|hv
      · rw [hv]; exact (hu _).trans (le_add_of_nonneg_right (hi _))
      rw [norm_sub_rev,hv]
      exact (hu _).trans (le_add_of_nonneg_left (hi _))
    rw [sum_add_distrib,e]
    linarith only [h₁]
  exact (add_le_add (h _ (.inl rfl)) (h _ (.inr rfl))).trans_eq (by ring)

def addr (M L : ℕ) (a : Site) := offset M (a+((L:ℤ),(L:ℤ)))

lemma fold_addr (hm : M = 4*L) {a : Site} (ha : a ∈ Gap.box L) :
    folding L (addr M L a) = a := by
  have hn := NeZero.pos M
  have h (x : ℤ) (hx : -(L:ℤ) ≤ x ∧ x ≤ L) : foldAxis L (↑(x+L) : ZMod M) = x := by
    have he : (↑(x+L) : ZMod M) = ↑(x+L).toNat := by
      rw [← Int.cast_natCast (R := ZMod M) ((x+L).toNat),Int.toNat_of_nonneg (by omega)]
    rw [he,foldAxis,ZMod.val_natCast_of_lt (by omega : (x+L).toNat < M),ite_eq_left (by omega)]
    omega
  exact Prod.ext (h _ ((Gap.mem_box _).mp ha).1) (h _ ((Gap.mem_box _).mp ha).2)

lemma fold_diff (hm : M = 4*L) (A : Site → Plane) {a v : Site}
    (ha : a ∈ Gap.box L) (hv : a+v ∈ Gap.box L) :
    diff (folded M L A) v (addr M L a) = A (a+v)-A a := by
  have h : addr M L a + offset M v = addr M L (a+v) := by
    rw [addr,addr,← offset_add,add_right_comm]
  rw [diff,h,folded,folded,fold_addr hm ha,fold_addr hm hv]

theorem fold_increments {n : ℝ} (hn : 2 < n) (hm : M = 4*L) (A : Site → Plane)
    (S : Finset (Site × NZ)) (hS : ∀ i ∈ S, i.1 ∈ Gap.box L ∧ i.1+i.2.1 ∈ Gap.box L ∧ i.2 ∈ cut N) :
    ∑ i ∈ S, Vibration.wt n i.2*‖A (i.1+i.2.1)-A i.1‖^2 ≤
      weightSum n*(16*G (Gap.box L) A) := by
  have h := (Vibration.weighted_le hn (cut N) (folded M L A)).trans
    (mul_le_mul_of_nonneg_left (fold_energy hm A) (weightSum_nonneg _))
  rw [← sum_product'] at h
  refine le_trans (sum_le_sum_of_injOn (fun i => (i.2,addr M L i.1)) ?_ ?_ ?_ ?_) h
  · intro i hi j hj e
    exact Prod.ext ((fold_addr hm (hS i hi).1).symm.trans
      ((congrArg (folding L) (congrArg Prod.snd e)).trans (fold_addr hm (hS j hj).1)))
      (congrArg Prod.fst e)
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_product.mpr ⟨(hS i hi).2.2,mem_univ _⟩
  · intro i hi; dsimp only
    rw [fold_diff hm _ (hS i hi).1 (hS i hi).2.1]
  exact fun i _ _ => mul_nonneg (wt_pos _ _).le (sq_nonneg _)

end LJ.Exp.Atlas.Replacement
