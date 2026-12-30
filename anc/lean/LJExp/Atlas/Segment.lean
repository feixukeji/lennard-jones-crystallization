import LJExp.Atlas.Local

/-! # Contracting a strip of short sampling edges

The number of subdivisions is shared by all rays from the centre. Two
nearby endpoints then yield rows of quadrilaterals whose diagonals are
also short. The only consistency rule used is the triangle rule.
-/

open Function
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Deformation.Gap
open Labels (Flag Stars)

variable {I : Type} [Fintype I] [Nonempty I] {P : I → Prop} {q : ℝ} {y : I → Plane}
  {z : Flag I} {x x' a b : Plane} {r : ℝ} {N k : ℕ} (s : Stars P q y)

def point (a b : Plane) (N k : ℕ) := a + ((k:ℝ)/N) • (b-a)

@[simp] lemma point_zero (a b : Plane) (N : ℕ) : point a b N 0 = a := by simp [point]

lemma point_last (a b : Plane) (hn : 0 < N) : point a b N N = b := by
  simp [point,hn.ne']

lemma scale (hk : k ≤ N) : (k:ℝ)/N ≤ 1 := by
  by_cases h : N = 0
  · simp [h]
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast hk)

lemma point_sum (a b : Plane) (hk : k ≤ N) :
    ‖point a b N k-a‖ + ‖point a b N k-b‖ = ‖b-a‖ := by
  have h : point a b N k-b = (1-(k:ℝ)/N) • (a-b) := by unfold point; module
  rw [h,point,add_sub_cancel_left,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (sub_nonneg.mpr (scale hk)),norm_sub_rev a b]
  ring

lemma point_close (a : Plane) (hx : ‖x-x'‖ ≤ r) (hk : k ≤ N) :
    ‖point a x N k-point a x' N k‖ ≤ r := by
  rw [point,point,add_sub_add_left_eq_sub,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (scale hk)).trans hx

lemma point_step (hn : 0 < N) (h : ‖b-a‖ ≤ N*r) (k : ℕ) :
    ‖point a b N (k+1)-point a b N k‖ ≤ r := by
  have e : point a b N (k+1) - point a b N k = (N:ℝ)⁻¹ • (b-a) := by
    simp only [point,Nat.cast_succ,div_eq_mul_inv]; module
  rw [e,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
  exact h

lemma nearest_self (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (i) :
    nearest y (y i) = i := by
  by_contra e
  have h := nearest_le y (y i) i
  rw [sub_self,norm_zero] at h
  linarith only [h,hs _ _ (Ne.symm e),aLJ_pos]

def follow (z : Flag I) (x : Plane) (N : ℕ) : ℕ → State I
  | 0 => (z,0)
  | k+1 => advance s (follow z x N k) (nearest y (point (y z.1) x N (k+1)))

lemma stay (h : deep P y z.1 (2*r+8)) (hx : ‖x-y z.1‖ ≤ r*aLJ) :
    deep P y (nearest y x) 8 := by
  apply h.step
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (y (nearest y x)) x (y z.1)
  rw [norm_sub_rev _ x] at h₁
  linarith only [h₁,hx,nearest_le y x z.1]

def fine (r : ℝ) (N : ℕ) := 0 < N ∧ r*aLJ ≤ N*(meshSize/2)

lemma exists_fine (r : ℝ) : ∃ N, fine r N := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (r*aLJ/(meshSize/2)))
  obtain ⟨a,b⟩ := max_lt_iff.mp hN
  exact ⟨N,by exact_mod_cast a,((div_lt_iff₀ (half_pos mesh_pos)).mp b).le⟩

omit [Fintype I] [Nonempty I] in
lemma along (hx : ‖x-y z.1‖ ≤ r*aLJ) (hk : k ≤ N) :
    ‖point (y z.1) x N k-y z.1‖ ≤ r*aLJ :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans ((point_sum _ _ hk).le.trans hx)

omit [Fintype I] [Nonempty I] in
lemma along_step (hf : fine r N) (hx : ‖x-y z.1‖ ≤ r*aLJ) (k : ℕ) :
    ‖point (y z.1) x N (k+1)-point (y z.1) x N k‖ ≤ meshSize/2 :=
  point_step hf.1 (hx.trans hf.2) k

variable (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000)
  (hb : Buffered P y) (hd : deep P y z.1 (2*r+8)) (hf : fine r N)

include hs hb hd hf in
lemma follow_base (hx : ‖x-y z.1‖ ≤ r*aLJ) (hk : k ≤ N) :
    (follow s z x N k).1.1 = nearest y (point (y z.1) x N k) := by
  induction k with
  | zero => rw [follow,point_zero,nearest_self hs]
  | succ k ih =>
    have h₁ := ih (by omega)
    have h₂ := (stay hd (along hx (by omega : k ≤ N))).center (by norm_num)
    rw [follow]
    apply advance_base s _ (by rwa [h₁])
    rw [h₁]
    exact neighbor hb h₂ (by rw [norm_sub_rev]; exact (along_step hf hx k).trans (half_le_self mesh_pos.le))

include hs hq hb hd hf in
lemma follow_close (hx : ‖x-y z.1‖ ≤ r*aLJ) (hx' : ‖x'-y z.1‖ ≤ r*aLJ)
    (he : ‖x-x'‖ ≤ meshSize/2) (hk : k ≤ N) :
    advance s (follow s z x N k) (nearest y (point (y z.1) x' N k)) =
      follow s z x' N k := by
  induction k with
  | zero =>
    rw [follow,follow,point_zero,nearest_self hs]
    have hz : deep P y z.1 8 := by
      have h₁ := stay hd (x := y z.1) (by rw [sub_self,norm_zero]; exact (norm_nonneg _).trans hx)
      rwa [nearest_self hs] at h₁
    rw [advance_eq s hs hq (z,0) (j := z.1) hz (by simp; have := aLJ_pos; positivity)
      (l := []) (by decide) rfl,go_nil]
  | succ k ih =>
    have hk' : k ≤ N := by omega
    let a := point (y z.1) x N k
    let b := point (y z.1) x N (k+1)
    let c := point (y z.1) x' N k
    let d := point (y z.1) x' N (k+1)
    have h₀ := follow_base s hs hb hd hf hx hk'
    have ha : deep P y (nearest y a) 8 := stay hd (along hx hk')
    have hb' : deep P y (nearest y b) 8 := stay hd (along hx hk)
    have hc : deep P y (nearest y c) 8 := stay hd (along hx' hk')
    have hab : ‖a-b‖ ≤ meshSize/2 := by rw [norm_sub_rev]; exact along_step hf hx k
    have hbd : ‖b-d‖ ≤ meshSize/2 := point_close _ he hk
    have hac : ‖a-c‖ ≤ meshSize/2 := point_close _ he hk'
    have hcd : ‖c-d‖ ≤ meshSize/2 := by rw [norm_sub_rev]; exact along_step hf hx' k
    have had : ‖a-d‖ ≤ meshSize := (norm_sub_le_norm_sub_add_norm_sub _ b _).trans
      (by linarith only [hab,hbd])
    have ht := half_le_self mesh_pos.le
    let X := follow s z x N k
    have e₀ : X.1.1 = nearest y a := h₀
    have hx₀ : deep P y X.1.1 8 := by rw [e₀]; exact ha
    have t (w u : Plane) (hw : ‖a-w‖ ≤ meshSize) (hu : ‖w-u‖ ≤ meshSize)
        (hu' : ‖a-u‖ ≤ meshSize) (hw' : deep P y (nearest y w) 8) :
        advance s (advance s X (nearest y w)) (nearest y u) = advance s X (nearest y u) :=
      triangle s hs hq X hx₀ (by rw [e₀]; exact neighbor hb (ha.center (by norm_num)) hw)
        (neighbor hb (hw'.center (by norm_num)) hu)
        (by rw [e₀]; exact neighbor hb (ha.center (by norm_num)) hu')
    rw [follow,follow,← ih hk']
    exact (t b d (hab.trans ht) (hbd.trans ht) had hb').trans
      (t c d (hac.trans ht) (hcd.trans ht) had hc).symm

end LJ.Exp.Atlas
