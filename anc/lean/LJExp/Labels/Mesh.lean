import LJExp.Labels.Star
import LJExp.Labels.Graph

/-! # Reversible flags for arbitrary finite configurations

The flags over a particle are indexed by the six directions in its star.
Reverse actual edges whose two endpoints pass the test; unmatched flags
are fixed by the reversal. Only the stars near a free particle matter.
-/

open Function Set
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels
open LJ LJ.Local

variable {ι : Type} {K : ι → Prop} {x : ι → Plane} {τ R : ℝ}

def turn (k : Fin 6) : Equiv.Perm (Flag ι) where
  toFun z := (z.1,z.2+k)
  invFun z := (z.1,z.2-k)
  left_inv _ := Prod.ext rfl (add_sub_cancel_right ..)
  right_inv _ := Prod.ext rfl (sub_add_cancel ..)

@[simp] lemma turn_base (z : Flag ι) (k) : (turn k z).1 = z.1 := rfl
@[simp] lemma turn_turn (z : Flag ι) (a b) : turn a (turn b z) = turn (b+a) z :=
  Prod.ext rfl (add_assoc ..)
@[simp] lemma turn_zero (z : Flag ι) : turn 0 z = z := Prod.ext rfl (add_zero _)

abbrev Flip (ι : Type) := Equiv.Perm (Flag ι)
def nb (f : Flip ι) (i : ι) (k : Fin 6) := (f (i,k)).1
def X (f : Flip ι) := f.trans (turn 3)
def Y (f : Flip ι) := ((turn 1).trans f).trans (turn 2)
lemma X_eq (f : Flip ι) (z) : X f z = turn 3 (f z) := rfl
lemma Y_eq (f : Flip ι) (z) : Y f z = turn 2 (f (turn 1 z)) := rfl

/-- The rotation system at a triangular face. -/
def face (f : Flip ι) (z : Flag ι) :=
  f (turn (-1) (f z)) = turn 1 (f (turn 1 z))

def anchored (K : ι → Prop) (z : Flag ι) := K z.1

def active (K : ι → Prop) (f : Flip ι) (i : ι) :=
  ¬ K i ∨ ∃ j k, ¬ K j ∧ nb f j k = i

def Fits (K : ι → Prop) (f : Flip ι) (τ : ℝ) (x : ι → Plane) :=
  ∀ i, active K f i → Local.HexAt τ x i (nb f i)

structure Mesh (K : ι → Prop) where
  f : Flip ι
  rev : Involutive f
  tri : ∀ z, active K f z.1 → face f z
  comm : ∀ z, ¬ K z.1 → Y f (X f z) = X f (Y f z)
  exit : ∀ P : Flag ι → Prop, (∀ z, P z → ¬ K z.1) →
    (∀ z, P z → P (X f z)) → (∀ z, P z → P (Y f z)) → ∀ z, ¬ P z

def Mesh.flat (g : Mesh K) : Flat (anchored K) := ⟨X g.f,Y g.f,g.comm,g.exit⟩

lemma triangle_X {f : Flip ι} {z : Flag ι} (h : face f z) :
    Y f (turn 1 (X f z)) = X f (turn 1 z) := by
  simp only [Y_eq,X_eq,turn_turn]
  rw [show (3+1+1:Fin 6) = -1 by decide,h,turn_turn]
  rfl

lemma triangle_Y (f : Flip ι) (z) : turn 1 (Y f z) = X f (turn 1 z) := by
  rw [Y_eq, X_eq, turn_turn]; rfl

lemma commute_faces {f : Flip ι} (hr : Involutive f) {z : Flag ι}
    (h : face f z) (h' : face f (turn 1 (f (turn 1 z)))) :
    Y f (X f z) = X f (Y f z) := by
  have e : f (turn 4 (f z)) = turn 1 (f (turn 2 (f (turn 1 z)))) := by
    unfold face at h h'
    rw [← h, hr, turn_turn, h, turn_turn, show (-1 + -1:Fin 6) = 4 by decide] at h'
    exact h'
  rw [X_eq, Y_eq, turn_turn, show (3+1:Fin 6) = 4 by decide, e, turn_turn, X_eq, Y_eq]
  rfl

structure Stars (K : ι → Prop) (τ : ℝ) (x : ι → Plane) where
  ν : Fan ι
  near_ok : ∀ i, near x K 4 i → Local.HexAt τ x i (ν i)
  small : τ ≤ 1/50

lemma stars_of_border (ht : τ ≤ 1/50) (hR : 4 ≤ R) (x : ι → Plane) :
    Nonempty (Stars (border τ R x) τ x) := by
  let n (i) := if h : Hexagonal τ x i then h.choose else fun _ : Fin 6 => i
  refine ⟨n, fun i hi => ?_, ht⟩
  have he := star_near hR hi
  unfold n; rw [dite_eq_left he]; exact he.choose_spec

namespace Stars
variable (s : Stars K τ x)

def Paired (u v : Flag ι) :=
  Local.HexAt τ x u.1 (s.ν u.1) ∧ Local.HexAt τ x v.1 (s.ν v.1) ∧
  s.ν u.1 u.2 = v.1 ∧ s.ν v.1 v.2 = u.1

lemma paired_unique {u v w : Flag ι} (h : s.Paired u v) (h' : s.Paired u w) : v = w := by
  obtain ⟨i,k⟩ := v
  obtain ⟨j,l⟩ := w
  have hij : i = j := h.2.2.1.symm.trans h'.2.2.1
  subst j
  exact Prod.ext rfl ((relax h.2.1 s.small).injective' (h.2.2.2.trans h'.2.2.2.symm))

def flip (u : Flag ι) : Flag ι :=
  if h : ∃ v, s.Paired u v then h.choose else u

lemma flip_of {u v} (h : s.Paired u v) : s.flip u = v := by
  have he := Exists.intro v h
  rw [flip,dite_eq_left he]
  exact s.paired_unique he.choose_spec h

lemma flip_inv : Involutive s.flip := by
  intro u
  by_cases h : ∃ v, s.Paired u v
  · obtain ⟨v,hv⟩ := h
    rw [s.flip_of hv]
    exact s.flip_of ⟨hv.2.1,hv.1,hv.2.2.2,hv.2.2.1⟩
  · simp [flip,h]

def f : Flip ι := ⟨s.flip,s.flip,s.flip_inv,s.flip_inv⟩

lemma paired {z : Flag ι} (hz : near x K 2 z.1) : s.Paired z (s.f z) := by
  have h := s.near_ok z.1 (by
    obtain ⟨j,hj,hd⟩ := hz
    exact ⟨j,hj,by linarith [aLJ_pos]⟩)
  have hd := h.norm_le s.small z.2
  have he := s.near_ok _ (hz.extend (by norm_num : (2:ℝ)+101/100 ≤ 4) hd)
  obtain ⟨b,hb⟩ := he.cover z.1 (h.ne z.2).symm (by rw [norm_sub_rev]; linarith [aLJ_pos])
  have hp : s.Paired z (s.ν z.1 z.2,b) := ⟨h,he,rfl,hb⟩
  change s.Paired z (s.flip z)
  rwa [s.flip_of hp]

lemma base {i : ι} (hi : near x K 2 i) (k : Fin 6) : nb s.f i k = s.ν i k :=
  (s.paired (z := (i,k)) hi).2.2.1.symm

lemma triangle {z : Flag ι} (hz : near x K 2 z.1) : face s.f z := by
  have p := s.paired (z := z) hz
  have p' := s.paired (z := turn 1 z) hz
  have h := relax p.1 s.small
  have all (k) : Hexagonal (1/50) x (s.ν z.1 k) :=
    ⟨_,relax (s.near_ok _ (hz.extend (by norm_num) (h.norm_le le_rfl k))) s.small⟩
  have rot {v : Flag ι} (hv : s.Paired z v) :
      s.ν v.1 (v.2-1) = s.ν z.1 (z.2+1) := by
    have he := relax hv.2.1 s.small
    have hb := hv.2.2.2
    rw [← hv.2.2.1] at he hb ⊢
    exact (two_sides h z.2 he hb (all _) (all _)).1
  have h2 : s.ν (s.f (turn 1 z)).1 ((s.f (turn 1 z)).2+1) = s.ν z.1 z.2 := by
    have he := relax p'.2.1 s.small
    have hb := p'.2.2.2
    rw [← p'.2.2.1] at he hb ⊢
    have e := (two_sides h (z.2+1) he hb (all _) (all _)).2
    rwa [add_sub_cancel_right] at e
  apply s.flip_of
  refine ⟨p.2.1,p'.2.1,?_,?_⟩
  · simpa only [turn, Equiv.coe_fn_mk, sub_eq_add_neg] using (rot p).trans p'.2.2.1
  · exact h2.trans p.2.2.1

lemma commute (z : Flag ι) (hz : ¬ K z.1) : Y s.f (X s.f z) = X s.f (Y s.f z) := by
  have hn := center_near (x := x) hz (by norm_num : (0:ℝ) ≤ 2)
  apply commute_faces s.flip_inv (s.triangle hn)
  have p := s.paired (z := turn 1 z) hn
  refine s.triangle ⟨z.1,hz,?_⟩
  rw [turn_base, ← p.2.2.1]
  exact (p.1.norm_le s.small _).trans (by linarith [aLJ_pos])

lemma active_near {i} (hi : active K s.f i) : near x K 2 i := by
  rcases hi with hn | ⟨j,k,hj,rfl⟩
  · exact center_near hn (by norm_num)
  · have h := center_near (x := x) hj (by norm_num : (0:ℝ) ≤ 2)
    rw [s.base h]
    exact ⟨j,hj,((s.paired (z := (j,k)) h).1.norm_le s.small k).trans (by linarith [aLJ_pos])⟩

lemma fits : Fits K s.f τ x := by
  intro i hi
  have hn := s.active_near hi
  rw [show nb s.f i = s.ν i from funext (s.base hn)]
  exact (s.paired (z := (i,0)) hn).1

variable [Fintype ι]

lemma exit (P : Flag ι → Prop) (h : ∀ z, P z → ¬K z.1)
    (hX : ∀ z, P z → P (X s.f z)) (hY : ∀ z, P z → P (Y s.f z)) :
    ∀ z, ¬ P z := by
  rintro z hz
  let T := Finset.univ.filter P
  obtain ⟨⟨i,k⟩,hi,hm⟩ := T.exists_max_image (fun u => x u.1 1)
    ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩
  have hp := (Finset.mem_filter.mp hi).2
  have hn := h _ hp
  have le (u : Flag ι) (hu : P u) : x u.1 1 ≤ x i 1 :=
    hm u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)
  have hg := s.fits i (Or.inl hn)
  have h0 : x (nb s.f i k) 1 ≤ x i 1 := le (X s.f (i,k)) (hX _ hp)
  have h1 : x (nb s.f i (k+1)) 1 ≤ x i 1 := le (Y s.f (i,k)) (hY _ hp)
  have h3 : x (nb s.f i (k+3)) 1 ≤ x i 1 := by
    apply le (s.f (i,k+3))
    apply back (X s.f) hX
    rw [X_eq, show s.f (s.f _) = _ from s.flip_inv _]
    simpa [turn, add_assoc, show (3:Fin 6)+3=0 by decide] using hp
  have h4 : x (nb s.f i (k+4)) 1 ≤ x i 1 := by
    apply le (turn (-1) (s.f (i,k+4)))
    apply back (Y s.f) hY
    rw [Y_eq, turn_turn, neg_add_cancel, turn_zero, show s.f (s.f _) = _ from s.flip_inv _]
    simpa [turn, add_assoc, show (4:Fin 6)+2=0 by decide] using hp
  obtain ⟨a,ha,hb⟩ := (relax hg s.small).two_up
  have deny (r : Fin 6) (hr : x i 1 < x (nb s.f i r) 1) : r = k+2 ∨ r = k+5 := by
    have ne (b) (hle : x (nb s.f i b) 1 ≤ x i 1) : r ≠ b := fun e => hr.not_ge (e ▸ hle)
    have := ne k h0
    have := ne (k+1) h1
    have := ne (k+3) h3
    have := ne (k+4) h4
    omega
  have h5 := deny a ha
  have h6 := deny (a+1) hb
  omega

def mesh : Mesh K :=
  ⟨s.f,s.flip_inv,fun _ hz => s.triangle (s.active_near hz),s.commute,s.exit⟩

end Stars
end LJ.Exp.Labels
