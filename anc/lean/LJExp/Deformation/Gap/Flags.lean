import LJExp.Deformation.Gap.Edges

/-! # Moving a labelled frame one step

The six copies of each centre make every step a permutation. This will
let us average windows without selecting mutually compatible origins.
-/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation.Gap
open LJ LJ.Low
open LJ.Local (eu cross hd lat rp ev)
open Labels (Flag Stars near)

variable {I : Type} {y u : I → Plane} {K : I → Prop} {q D : ℝ}

def far (K : I → Prop) (y : I → Plane) (D : ℝ) (i : I) := ¬near y K D i

lemma stars (h : clean K y q (D+4)) (hq : q ≤ 1/50) :
    Nonempty (Stars (far K y D) q y) := by
  let ν := fun i => if h : Local.Hexagonal q y i then h.choose else fun _ : Fin 6 => i
  refine ⟨ν,?_,hq⟩
  rintro i ⟨j,hj,hij⟩
  obtain ⟨k,hk,hjk⟩ := not_not.mp hj
  have he := h k hk i ((norm_sub_le_norm_sub_add_norm_sub _ (y j) _).trans (by linarith))
  simp only [ν,dite_eq_left he]
  exact he.choose_spec

variable {P : I → Prop} (s : Stars P q y)

def roll (k : Fin 6) : Equiv.Perm (Flag I) :=
  ((Labels.turn k).trans s.f).trans (Labels.turn (3-k))

def dest (z : Flag I) (k : Fin 6) := (roll s k z).1
def ray (z : Flag I) := y (dest s z 0) - y z.1

lemma dest_nb (z : Flag I) (k : Fin 6) : dest s z k = Labels.nb s.f z.1 (z.2+k) := rfl

lemma back (z : Flag I) (k : Fin 6) : dest s (roll s k z) (k+3) = z.1 := by
  change (s.f (Labels.turn (k+3) (Labels.turn (3-k) (s.f (Labels.turn k z))))).1 = _
  have h : ∀ k : Fin 6, 3-k+(k+3) = 0 := by decide
  rw [Labels.turn_turn,h,Labels.turn_zero]
  exact congrArg Prod.fst (s.flip_inv (Labels.turn k z)) |>.trans (Labels.turn_base z k)

lemma hop (z : Flag I) (k : Fin 6) :
    ‖y (dest s z k) - y z.1‖ ≤ 101/100*aLJ := by
  let t := Labels.turn k z
  change ‖y (s.flip t).1 - y t.1‖ ≤ _
  by_cases h : ∃ w, s.Paired t w
  · obtain ⟨w,hw⟩ := h
    rw [s.flip_of hw,← hw.2.2.1]
    exact hw.1.norm_le s.small _
  · rw [Labels.Stars.flip,dite_eq_right h,sub_self,norm_zero]
    have := aLJ_pos
    positivity

lemma star {z : Flag I} (h : ¬P z.1) : Local.HexAt q y z.1 (dest s z) := by
  have hh := s.fits z.1 (.inl h)
  have he : dest s z = fun k => Labels.nb s.f z.1 (k+z.2) :=
    funext fun k => (dest_nb s z k).trans (congrArg _ (add_comm _ _))
  rw [he]
  exact hh.shift _

lemma spoke_error {z : Flag I} (h : ¬P z.1) (k : Fin 6) :
    ‖y (dest s z k) - y z.1 - rp k (ray s z)‖ ≤ 4*q*aLJ := by
  have hg := star s h
  refine (hg.approx s.small k).trans ?_
  have h₀ := mul_nonneg hg.tau_nonneg aLJ_pos.le
  have hh : (if (k:ℕ) ≤ 3 then ((k:ℕ):ℝ) else 6-((k:ℕ):ℝ)) ≤ 3 := by
    fin_cases k <;> norm_num
  linarith only [h₀,mul_le_mul_of_nonneg_left hh h₀]

lemma rotate_opposite (k : Fin 6) (x : Plane) :
    rp ((k+3 : Fin 6) : ℕ) x = -rp k x := by
  have h := fun n => Local.rp_add_three n x
  fin_cases k
  · exact h 0
  · exact h 1
  · exact h 2
  · change rp 0 x = -rp 3 x; rw [h 0,neg_neg]
  · change rp 1 x = -rp 4 x; rw [h 1,neg_neg]
  · change rp 2 x = -rp 5 x; rw [h 2,neg_neg]

lemma ray_error {z : Flag I} (k : Fin 6) (h : ¬P z.1) (h' : ¬P (roll s k z).1) :
    ‖ray s (roll s k z) - ray s z‖ ≤ 8*q*aLJ := by
  have a := spoke_error s h k
  have b := spoke_error s h' (k+3)
  rw [back,rotate_opposite] at b
  rw [← Local.norm_rp k,Local.rp_sub]
  have he : rp k (ray s (roll s k z)) - rp k (ray s z) =
      (y z.1 - y (roll s k z).1 - -rp k (ray s (roll s k z))) +
        (y (dest s z k) - y z.1 - rp k (ray s z)) := by unfold dest; abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add b a).trans_eq (by ring))

def walk : List (Fin 6) → Equiv.Perm (Flag I)
  | [] => Equiv.refl _
  | k::l => (walk l).trans (roll s k)

def endpoint (l : List (Fin 6)) := (l.map eu).sum

lemma path_exists (d : ℕ) (v : Site) (h : hd v ≤ d) :
    ∃ l : List (Fin 6), l.length ≤ d ∧ endpoint l = v := by
  induction d generalizing v with
  | zero =>
    have hv : v = 0 := by unfold Local.hd at h; ext <;> simp <;> omega
    exact ⟨[],le_rfl,hv.symm⟩
  | succ d ih =>
    rcases Nat.eq_or_lt_of_le h with he|he
    · obtain ⟨k,hk⟩ := Local.hd_step he
      obtain ⟨l,hl,hl'⟩ := ih _ hk
      refine ⟨k::l,by simp [hl],?_⟩
      change eu k + endpoint l = v
      rw [hl',add_sub_cancel]
    obtain ⟨l,hl,hl'⟩ := ih v (by omega)
    exact ⟨l,by omega,hl'⟩

def path (v : Site) := (path_exists _ v le_rfl).choose
lemma path_len (v : Site) : (path v).length ≤ hd v := (path_exists _ v le_rfl).choose_spec.1
lemma path_end (v : Site) : endpoint (path v) = v := (path_exists _ v le_rfl).choose_spec.2

lemma path_unit (k : Fin 6) : path (eu k) = [k] := by
  have h := path_len (eu k)
  have he := path_end (eu k)
  rw [show hd (eu k) = 1 from (by decide : ∀ k, hd (eu k) = 1) k] at h
  cases hl : path (eu k) with
  | nil =>
    rw [hl] at he
    exact False.elim ((by decide : ∀ k, eu k ≠ 0) k he.symm)
  | cons a l =>
    rw [hl] at h he
    have hz : l = [] := List.length_eq_zero_iff.mp (by simp at h; simp [h])
    subst l
    simp only [endpoint,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at he
    rw [(by decide : ∀ a b, eu a = eu b → a = b) a k he]

def move (v : Site) := walk s (path v)

lemma move_unit (k : Fin 6) : move s (eu k) = roll s k := by
  rw [move,path_unit]; rfl

lemma walk_dist (l : List (Fin 6)) (z : Flag I) :
    ‖y (walk s l z).1 - y z.1‖ ≤ 2 * l.length * aLJ := by
  induction l with
  | nil => simp [walk]
  | cons k l ih =>
    refine (norm_sub_le_norm_sub_add_norm_sub _ (y (walk s l z).1) _).trans ?_
    have hh := hop s (walk s l z) k
    rw [List.length_cons,Nat.cast_succ]
    change ‖y (dest s (walk s l z) k) - _‖ + _ ≤ _
    linarith [aLJ_pos]

lemma walk_approx {z : Flag I} (l : List (Fin 6))
    (h : ∀ i, ‖y i-y z.1‖ ≤ 2*l.length*aLJ → ¬P i) :
    ‖ray s (walk s l z) - ray s z‖ ≤ 8*q*aLJ*l.length ∧
    ‖y (walk s l z).1 - y z.1 - lat (ray s z) (endpoint l)‖ ≤
      4*q*aLJ*(l.length:ℝ)^2 := by
  induction l with
  | nil => simp [walk,endpoint,Local.lat]
  | cons k l ih =>
    have h₀ : 2*(l.length:ℝ)*aLJ ≤ 2*((k::l).length:ℝ)*aLJ := by
      have := aLJ_pos
      gcongr
      simp
    obtain ⟨ha,hb⟩ := ih (fun i hi => h i (hi.trans h₀))
    have hp := h _ ((walk_dist s l z).trans h₀)
    have hp' := h _ (walk_dist s (k::l) z)
    let w := walk s l z
    rw [List.length_cons,Nat.cast_succ]
    constructor
    · exact (norm_sub_le_norm_sub_add_norm_sub _ (ray s w) _).trans
        ((add_le_add (ray_error s k hp hp') ha).trans_eq (by ring))
    have h₁ : ‖y (dest s w k) - y w.1 - rp k (ray s z)‖ ≤
        4*q*aLJ + 8*q*aLJ*l.length := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (rp k (ray s w)) _).trans
        (add_le_add (spoke_error s hp k) ?_)
      rw [← Local.rp_sub,Local.norm_rp]
      exact ha
    have e : y (walk s (k::l) z).1 - y z.1 - lat (ray s z) (endpoint (k::l)) =
        (y (dest s w k)-y w.1-rp k (ray s z)) +
          (y w.1-y z.1-lat (ray s z) (endpoint l)) := by
      rw [show endpoint (k::l) = eu k + endpoint l from rfl,lat_add,Local.lat_eu]
      change y (dest s w k) - _ - _ = _
      abel
    rw [e]
    exact (norm_add_le _ _).trans ((add_le_add h₁ hb).trans_eq (by ring))

end LJ.Exp.Deformation.Gap
