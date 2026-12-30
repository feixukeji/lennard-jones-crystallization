import LJExp.Atlas.Segment

/-! # Developing the physical disc in lattice coordinates

The development is defined by following subdivided straight segments.
Along the segment joining two neighbours every nearest particle is a
neighbour of each endpoint, by the triangle inequality. This determines
the continuation of the development across each edge.
-/

open Function
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Deformation.Gap
open Labels (Flag Stars)
open LJ.Low (Site)

variable {I : Type} [Fintype I] [Nonempty I] {P : I → Prop} {q : ℝ} {y : I → Plane}
  {z : Flag I} {i j : I} {x : Plane} {r : ℝ} {N k : ℕ} (s : Stars P q y)

lemma convex_point {a b : Plane} (ha : ‖a-x‖ ≤ r) (hb : ‖b-x‖ ≤ r) (hk : k ≤ N) :
    ‖point a b N k-x‖ ≤ r := by
  have h := (convex_closedBall x r) (mem_closedBall_iff_norm.mpr ha)
    (mem_closedBall_iff_norm.mpr hb) (sub_nonneg.mpr (scale hk))
    (by positivity : (0:ℝ) ≤ k/N) (by ring)
  rw [mem_closedBall_iff_norm] at h
  exact le_trans (le_of_eq (by unfold point; congr 2; module)) h

lemma edge_nearest (hj : ‖y j-y i‖ ≤ 13/10*aLJ) (hk : k ≤ N) :
    ‖y (nearest y (point (y i) (y j) N k))-y i‖ ≤ 13/10*aLJ := by
  let p := point (y i) (y j) N k
  have h := norm_sub_le_norm_sub_add_norm_sub (y (nearest y p)) p (y i)
  rw [norm_sub_rev _ p] at h
  exact h.trans ((add_le_add (nearest_le y _ j) le_rfl).trans
    (by rw [add_comm]; exact (point_sum (y i) (y j) hk).le.trans hj))

def develop (z : Flag I) (N : ℕ) (x : Plane) := follow s z x N N

variable (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000)
  (hb : Buffered P y) (hd : deep P y z.1 (2*r+8)) (hf : fine r N)

include hs hb hd hf in
lemma develop_base (hx : ‖x-y z.1‖ ≤ r*aLJ) : (develop s z N x).1.1 = nearest y x := by
  rw [develop,follow_base s hs hb hd hf hx le_rfl,point_last _ _ hf.1]

include hs hq hb hd hf in
lemma develop_step {x' : Plane} (hx : ‖x-y z.1‖ ≤ r*aLJ)
    (hx' : ‖x'-y z.1‖ ≤ r*aLJ) (he : ‖x-x'‖ ≤ meshSize/2) :
    advance s (develop s z N x) (nearest y x') = develop s z N x' := by
  simpa only [develop,point_last _ _ hf.1] using follow_close s hs hq hb hd hf hx hx' he le_rfl

include hs hq hb hd hf in
lemma develop_edge (hi : ‖y i-y z.1‖ ≤ r*aLJ) (hj : ‖y j-y z.1‖ ≤ r*aLJ)
    (he : ‖y j-y i‖ ≤ 13/10*aLJ) :
    advance s (develop s z N (y i)) j = develop s z N (y j) := by
  let X := develop s z N (y i)
  have e : X.1.1 = i := (develop_base s hs hb hd hf hi).trans (nearest_self hs i)
  have hz : deep P y X.1.1 8 := by
    rw [develop_base s hs hb hd hf hi]
    exact stay hd hi
  obtain ⟨M,hM⟩ := exists_fine (13/10)
  let a := fun k => point (y i) (y j) M k
  have ha (k) (hk : k ≤ M) : ‖a k-y z.1‖ ≤ r*aLJ := convex_point hi hj hk
  have eq (k) (hk : k ≤ M) :
      advance s X (nearest y (a k)) = develop s z N (a k) := by
    induction k with
    | zero =>
      simp only [a,point_zero]
      exact develop_step s hs hq hb hd hf hi hi (by rw [sub_self,norm_zero]; exact
        (half_pos mesh_pos).le)
    | succ k ih =>
      have hk' : k ≤ M := by omega
      have hstep : ‖a k-a (k+1)‖ ≤ meshSize/2 := by
        rw [norm_sub_rev]; exact point_step hM.1 (he.trans hM.2) k
      have h₁ := develop_step s hs hq hb hd hf (ha k hk') (ha _ hk) hstep
      rw [← ih hk'] at h₁
      refine Eq.trans ?_ h₁
      exact (triangle s hs hq X hz
        (by rw [e]; exact edge_nearest he hk')
        (neighbor hb ((stay hd (ha _ hk')).center (by norm_num))
          (hstep.trans (half_le_self mesh_pos.le)))
        (by rw [e]; exact edge_nearest he hk)).symm
  simpa only [a,point_last _ _ hM.1,nearest_self hs] using eq M le_rfl

include hs hq in
lemma develop_center (hz : deep P y z.1 8) (N : ℕ) : develop s z N (y z.1) = (z,0) := by
  have e (k) : follow s z (y z.1) N k = (z,0) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [follow,ih,point,sub_self,smul_zero,add_zero,nearest_self hs]
      rw [advance_eq s hs hq (z,0) (j := z.1) hz
        (by simp; have := aLJ_pos; positivity) (l := []) (by decide) rfl,go_nil]
  exact e N

include hs hq hb hd hf in
theorem read_walk (l : List (Fin 6)) (hl : 2*(l.length:ℝ) ≤ r) :
    develop s z N (y (walk s l z).1) = endpointState s z l := by
  have hr := le_trans (by positivity : 0 ≤ 2*(l.length:ℝ)) hl
  have aux (t : List (Fin 6)) (ht : 2*(t.length:ℝ) ≤ r) :
      ‖y (walk s t z).1 - y z.1‖ ≤ r*aLJ :=
    (walk_dist s _ _).trans (mul_le_mul_of_nonneg_right ht aLJ_pos.le)
  induction l with
  | nil =>
    simpa [endpointState,walk,endpoint] using develop_center s hs hq
      (hd.mono (by linarith : 8 ≤ 2*r+8)) N
  | cons k l ih =>
    have hl' : 2*(l.length:ℝ) ≤ r := by
      rw [List.length_cons,Nat.cast_succ] at hl; linarith
    let X := endpointState s z l
    have he : ‖y (walk s (k::l) z).1-y (walk s l z).1‖ ≤ 13/10*aLJ :=
      (hop s _ k).trans (by linarith [aLJ_pos])
    rw [← develop_edge s hs hq hb hd hf (aux l hl') (aux _ hl) he,ih hl']
    have hx : deep P y X.1.1 8 := deep.walk s hd l (by linarith)
    rw [advance_eq s hs hq X hx he (l := [k]) (by simp) rfl]
    simp only [X,go,endpointState,walk,Equiv.trans_apply,Equiv.refl_apply,
      endpoint,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,zero_add,add_comm]

omit [Nonempty I] in
theorem inverse (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000)
    (hb : Buffered P y) (hz : deep P y z.1 (4*N+8)) :
    ∃ f : I → State I, ∀ l : List (Fin 6), l.length ≤ N →
      f (walk s l z).1 = (walk s l z,endpoint l) := by
  let _ : Nonempty I := ⟨z.1⟩
  obtain ⟨M,hM⟩ := exists_fine (2*N)
  have hd' : deep P y z.1 (2*(2*N)+8) := by
    rw [show 2*(2*(N:ℝ))+8 = 4*N+8 by ring]; exact hz
  exact ⟨fun i => develop s z M (y i),fun l hl =>
    read_walk s hs hq hb hd' hM l (by gcongr)⟩

omit [Nonempty I] in
theorem move_injective (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000)
    (hb : Buffered P y) (hz : deep P y z.1 (4*N+8)) :
    Set.InjOn (fun v => (move s v z).1) {v | Local.hd v ≤ N} := by
  obtain ⟨f,hf⟩ := inverse s hs hq hb hz
  intro v hv w hw eq
  have e := congrArg f eq
  change f (walk s (path v) z).1 = f (walk s (path w) z).1 at e
  rw [hf _ ((path_len v).trans hv),hf _ ((path_len w).trans hw),path_end,path_end] at e
  exact congrArg Prod.snd e

end LJ.Exp.Atlas
