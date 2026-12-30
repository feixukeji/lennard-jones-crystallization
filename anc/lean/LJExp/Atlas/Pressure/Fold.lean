import LJExp.Atlas.Pressure.Charts
import LJExp.Deformation.Resistance

/-! # The local point dual on an intrinsic square

Reflect each coordinate at the ends of the interval to put the field on
a torus without adding jumps at the seam. Each point has at most four
preimages. The rotation at each site is fixed by the developed flag.
-/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation
open Labels (Flag Stars)
open LJ.Low (Site)

variable {M L : ℕ} [NeZero M]

def foldAxis (L : ℕ) (i : ZMod M) : ℤ :=
  if i.val ≤ 2*L then (i.val:ℤ) - L else 3*(L:ℤ) - i.val

def folding (L : ℕ) (i : Tor M) : Site := (foldAxis L i.1,foldAxis L i.2)

lemma fold_mem (hm : M = 4*L) (i : Tor M) : folding L i ∈ Gap.box L := by
  have ha := i.1.val_lt
  have hb := i.2.val_lt
  rw [Gap.mem_box]
  simp only [folding,foldAxis]
  split_ifs <;> omega

lemma fold_cover (hm : M = 4*L) {a : Site} (ha : a ∈ Gap.box L) :
    ∃ i : Tor M, folding L i = a := by
  have hp := NeZero.pos M
  have h (x : ℤ) (hx : -(L:ℤ) ≤ x ∧ x ≤ L) :
      foldAxis L ((x+L).toNat : ZMod M) = x := by
    rw [foldAxis,ZMod.val_natCast_of_lt (by omega : (x+L).toNat < M),ite_eq_left (by omega)]
    omega
  obtain ⟨h₁,h₂⟩ := (Gap.mem_box _).mp ha
  exact ⟨(((a.1+L).toNat : ZMod M),((a.2+L).toNat : ZMod M)),Prod.ext (h a.1 h₁) (h a.2 h₂)⟩

lemma axis_step (hm : M = 4*L) (i : ZMod M) :
    foldAxis L (i+1) = foldAxis L i + 1 ∨ foldAxis L (i+1) = foldAxis L i - 1 := by
  have hi := i.val_lt
  have hv : (i+1).val = i.val+1 ∨ ((i+1).val = 0 ∧ i.val+1 = M) := by
    have h : i + 1 = ((i.val+1:ℕ) : ZMod M) := by simp
    rw [h]
    by_cases h₀ : i.val+1 < M
    · exact .inl (ZMod.val_natCast_of_lt h₀)
    have h₁ : i.val+1 = M := by omega
    exact .inr ⟨by rw [h₁]; simp,h₁⟩
  unfold foldAxis
  split_ifs <;> omega

lemma fold_step (hm : M = 4*L) (i : Tor M) {d : Site} (hd : d = (1,0) ∨ d = (0,1)) :
    ∃ k : Fin 6, folding L (i+offset M d) = folding L i + Local.eu k := by
  rcases hd with rfl|rfl
  · rcases axis_step hm i.1 with h|h
    · exact ⟨0,by ext <;> simp [folding,offset,Local.eu,h]⟩
    · exact ⟨3,by ext <;> simp [folding,offset,Local.eu,h,sub_eq_add_neg]⟩
  · rcases axis_step hm i.2 with h|h
    · exact ⟨1,by ext <;> simp [folding,offset,Local.eu,h]⟩
    · exact ⟨4,by ext <;> simp [folding,offset,Local.eu,h,sub_eq_add_neg]⟩

lemma fold_sum {A : Type} [Fintype A] (hm : M = 4*L) (f : Site → A)
    (hi : Set.InjOn f (Gap.box L)) (g : A → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ i : Tor M, g (f (folding L i)) ≤ 4 * ∑ a, g a := by
  let tag := fun i : ZMod M => decide (i.val ≤ 2*L)
  let j := fun i : Tor M => ((tag i.1,tag i.2),f (folding L i))
  have ht {a b : ZMod M} (h : tag a = tag b) (he : foldAxis L a = foldAxis L b) : a = b := by
    apply ZMod.val_injective M
    unfold tag at h
    unfold foldAxis at he
    by_cases ha : a.val ≤ 2*L <;> by_cases hb : b.val ≤ 2*L <;>
      simp [ha,hb] at h <;> split_ifs at he <;> omega
  have hj : Function.Injective j := by
    intro a b h
    have h₁ := hi (fold_mem hm a) (fold_mem hm b) (congrArg Prod.snd h)
    have h₂ : (tag a.1,tag a.2) = (tag b.1,tag b.2) := congrArg Prod.fst h
    exact Prod.ext (ht (congrArg Prod.fst h₂) (congrArg Prod.fst h₁))
      (ht (congrArg Prod.snd h₂) (congrArg Prod.snd h₁))
  have h : ∑ i : Tor M, g (f (folding L i)) ≤ ∑ i : (Bool × Bool) × A, g i.2 :=
    sum_le_sum_of_injOn j hj.injOn (subset_univ _) (fun _ _ => le_rfl) (fun i _ _ => hg _)
  refine h.trans_eq ?_
  rw [Fintype.sum_prod_type]
  norm_num [sum_const]

variable {I : Type} [Fintype I] {P : I → Prop} {q : ℝ} {y : I → Plane} {z : Flag I}
  (s : Stars P q y)

lemma fold_gradient (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000)
    (hz : deep P y z.1 (100*L+40)) (hm : M = 4*L) (u : I → Plane) :
    gradSq (fun i : Tor M => field s z u (folding L i)) ≤ 48 * Intrinsic.gradient s u := by
  have hn := NeZero.pos M
  have hL : 1 ≤ L := by omega
  let f := fun v => Gap.move s v z
  let g := fun a => Gap.unitSq (Intrinsic.step s u a)
  have hi : Set.InjOn f (Gap.box L) := by
    intro a ha b hb h
    exact move_injective s hs hq (buffered s)
      (hz.mono (d := 4*((2*L:ℕ):ℝ)+8) (by push_cast; linarith))
      (hd_box ha) (hd_box hb) (congrArg Prod.fst h)
  have h₁ := fold_sum hm f hi g (fun _ => Gap.unit_nn _)
  have ht : ∑ a, g a = 6 * Intrinsic.gradient s u := Intrinsic.units s u
  let v := fun i : Tor M => field s z u (folding L i)
  have bound (d : Site) (hd : d = (1,0) ∨ d = (0,1)) :
      ∑ i, ‖diff v d i‖^2 ≤ 4 * ∑ a, g a := by
    refine le_trans (sum_le_sum fun i _ => ?_) h₁
    obtain ⟨k,hk⟩ := fold_step hm i hd
    have h₂ := compose s hs hq (N := 4*L) (hz.mono (by push_cast; linarith))
      (by have := hd_box (fold_mem hm i); have := hd_box (Gap.box_unit hL k)
          omega : Local.hd (folding L i) + Local.hd (Local.eu k) ≤ 4*L)
    change ‖field s z u (folding L (i+offset M d)) - field s z u (folding L i)‖^2 ≤ _
    rw [hk,field,← h₂]
    exact single_le_sum (f := fun j => ‖Intrinsic.step s u (f (folding L i)) (Local.eu j)‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ k)
  exact (add_le_add (bound _ (.inl rfl)) (bound _ (.inr rfl))).trans_eq (by rw [ht]; ring)

lemma deep_dual (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000)
    (hz : deep P y z.1 (100*L+40)) (hL : 1 ≤ L) {a b : Site}
    (ha : a ∈ Gap.box L) (hb : b ∈ Gap.box L) (u : I → Plane) :
    ‖field s z u a - field s z u b‖^2 ≤ 768 * Pinned.H (4*L) * Intrinsic.gradient s u := by
  let M := 4*L
  let nz : NeZero M := ⟨by unfold M; omega⟩
  obtain ⟨i,hi⟩ := fold_cover (M := M) rfl ha
  obtain ⟨j,hj⟩ := fold_cover (M := M) rfl hb
  have e := Pinned.point_diff (fun i : Tor M => field s z u (folding L i)) i j
  rw [hi,hj] at e
  exact e.trans ((mul_le_mul_of_nonneg_left (fold_gradient s hs hq hz (M := M) rfl u)
    (mul_nonneg (by norm_num) (zero_le_one.trans (Pinned.H_one M)))).trans_eq (by unfold M; ring))

end LJ.Exp.Atlas.Pressure
