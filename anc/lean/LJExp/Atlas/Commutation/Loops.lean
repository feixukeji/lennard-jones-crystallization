import LJExp.Atlas.Local

/-! # Shortening closed lattice walks

In a nonempty closed walk some step has nonpositive projection on the
first one. Move it next to the first step by adjacent swaps. The two
directions then sum to zero or to one unit direction. All intermediate
walks have length at most the original length.
-/

open Function
noncomputable section
namespace LJ.Exp.Atlas.Commutation
open LJ Deformation Deformation.Gap
open Labels (Flag Stars)
open LJ.Low (Site)
open LJ.Local (eu)

variable {I : Type} {P : I → Prop} {q : ℝ} {y : I → Plane} {z : Flag I}
  {D : ℕ} (s : Stars P q y)

private def proj (v w : Site) :=
  (2*v.1 + v.2)*w.1 + (v.1 + 2*v.2)*w.2

private lemma proj_add (v a b : Site) : proj v (a+b) = proj v a + proj v b := by
  simp only [proj,Prod.fst_add,Prod.snd_add]
  ring

private lemma shorten {k : Fin 6} {l : List (Fin 6)} (h : endpoint (k::l) = 0) :
    ∃ j ∈ l, ∃ r : List (Fin 6), r.length ≤ 1 ∧ endpoint r = eu k + eu j := by
  have hex : ∃ j ∈ l, proj (eu k) (eu j) ≤ 0 := by
    by_contra! hn
    have hh : 0 ≤ proj (eu k) (endpoint l) := by
      clear h
      induction l with
      | nil => simp [endpoint,proj]
      | cons a l ih =>
        change 0 ≤ proj (eu k) (eu a + endpoint l)
        rw [proj_add]
        exact add_nonneg (hn a List.mem_cons_self).le (ih fun j hj => hn j (List.mem_cons_of_mem _ hj))
    have he := congrArg (proj (eu k)) h
    change proj (eu k) (eu k + endpoint l) = proj (eu k) 0 at he
    rw [proj_add, show proj (eu k) 0 = 0 by simp [proj]] at he
    have hpos : ∀ i : Fin 6, 0 < proj (eu i) (eu i) := by decide
    exact (add_pos_of_pos_of_nonneg (hpos k) hh).ne' he
  obtain ⟨j,hj,hjk⟩ := hex
  have hpair : ∀ a b : Fin 6, proj (eu a) (eu b) ≤ 0 →
      eu a + eu b = 0 ∨ ∃ d, eu a + eu b = eu d := by decide
  refine ⟨j,hj,?_⟩
  rcases hpair _ _ hjk with he|⟨d,he⟩
  · exact ⟨[],by decide,he.symm⟩
  · exact ⟨[d],le_rfl,by simp [endpoint,he]⟩

variable (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
  (hq : q ≤ 1/10000) (hz : deep P y z.1 (2*D+8))

include hs hq hz

private lemma replace {l t b : List (Fin 6)} (hl : l.length ≤ 4) (ht : t.length ≤ 4)
    (hb : b.length ≤ D) (he : endpoint l = endpoint t) :
    walk s (l++b) z = walk s (t++b) z := by
  have hd : deep P y (walk s b z).1 8 := hz.walk s b (by gcongr)
  rw [walk_append,walk_append]
  exact congrArg Prod.fst (local_consistency s hs hq hd hl ht (Or.inr he))

private lemma bring (j : Fin 6) (a b : List (Fin 6)) (hlen : (a++j::b).length ≤ D) :
    walk s (a++j::b) z = walk s (j::(a++b)) z := by
  induction a with
  | nil => rfl
  | cons k a ih =>
    simp only [List.length_append,List.length_cons] at hlen
    have h₁ := ih (by simp only [List.length_append,List.length_cons]; omega)
    have h₂ := replace s hs hq hz (l := [k,j]) (t := [j,k]) (b := a++b)
      (by simp) (by simp) (by rw [List.length_append]; omega)
      (by simp [endpoint,add_comm])
    exact (congrArg (roll s k) h₁).trans h₂

theorem closed {l : List (Fin 6)} (hl : l.length ≤ D) (he : endpoint l = 0) : walk s l z = z := by
  suffices ∀ n : ℕ, ∀ t : List (Fin 6), t.length ≤ n → t.length ≤ D → endpoint t = 0 →
      walk s t z = z from this _ l le_rfl hl he
  intro n
  induction n with
  | zero =>
    intro t ht _ _
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ht)]
    rfl
  | succ n ih =>
    rintro (_|⟨k,t⟩) ht hD h₀
    · rfl
    obtain ⟨j,hj,r,hr,hr'⟩ := shorten h₀
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hj
    have h₁ := bring s hs hq hz j a b (by simpa using (Nat.le_of_succ_le hD))
    simp only [List.length_cons,List.length_append] at ht hD
    have h₂ := replace s hs hq hz (l := [k,j]) (t := r) (b := a++b)
      (by simp) (by omega) (by rw [List.length_append]; omega) (by simp [endpoint] at hr' ⊢; exact hr'.symm)
    refine (congrArg (roll s k) h₁).trans (h₂.trans (ih _ (by rw [List.length_append,List.length_append]; omega)
      (by rw [List.length_append,List.length_append]; omega) ?_))
    change eu k + endpoint (a ++ j::b) = 0 at h₀
    rw [end_append] at h₀
    change eu k + (endpoint a + (eu j + endpoint b)) = 0 at h₀
    rw [end_append,end_append,hr']
    exact Eq.trans (by abel) h₀

end LJ.Exp.Atlas.Commutation
