import LJExp.Atlas.Inverse

/-! # Reaching a physical neighbour by a short word -/

noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Deformation.Gap
open Labels (Flag Stars)
open LJ.Low (Site)

variable {I : Type} {P : I → Prop} {q : ℝ} {y : I → Plane} {z : Flag I} {N : ℕ}
  (s : Stars P q y)

lemma word_length (l : List (Fin 6)) : Local.hd (endpoint l) ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons k l ih =>
    change Local.hd (Local.eu k+endpoint l) ≤ l.length + 1
    unfold Local.hd at *
    fin_cases k <;> simp [Local.eu] <;> omega

theorem reach (hz : deep P y z.1 (2*N)) {j : I}
    (hj : 5*‖y j-y z.1‖ ≤ N*aLJ) :
    ∃ l : List (Fin 6), l.length ≤ N ∧ (walk s l z).1 = j ∧
      l.length * aLJ ≤ 5*‖y j-y z.1‖ := by
  have ha := aLJ_pos
  induction N generalizing z with
  | zero =>
    have h := star s (hz.center (by simp))
    have e := Labels.unique_near h s.small (j := j) (by push_cast at hj; linarith)
    exact ⟨[],le_rfl,e.symm,by simp [e]⟩
  | succ N ih =>
    by_cases h : j = z.1
    · exact ⟨[],Nat.zero_le _,h.symm,by simp [h]⟩
    obtain ⟨a,he⟩ := Labels.short_step (star s (hz.center (by positivity))) s.small h
    have h₀ : deep P y (roll s a z).1 (2*N) := by
      apply hz.step
      rw [Nat.cast_succ]
      change ‖y (dest s z a)-y z.1‖ + _ ≤ _
      linarith only [hop s z a,ha]
    have h₁ : 5*‖y j-y (roll s a z).1‖ ≤ N*aLJ := by
      rw [Nat.cast_succ] at hj
      change 5*‖y j-y (dest s z a)‖ ≤ _
      linarith only [hj,he]
    obtain ⟨l,hl,hend,hbound⟩ := ih h₀ h₁
    refine ⟨l++[a],by simp [hl],by rw [walk_append]; exact hend,?_⟩
    rw [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
    change l.length*aLJ ≤ 5*‖y j-y (dest s z a)‖ at hbound
    linarith only [he,hbound]

lemma length_walk (l : List (Fin 6)) (z : Flag I) :
    length y z.1 (walk s l z).1 ≤ 2*l.length :=
  (div_le_iff₀ aLJ_pos).mpr (walk_dist s l z)

lemma length_move (v : Site) (z : Flag I) :
    length y z.1 (move s v z).1 ≤ 2*(Local.hd v:ℝ) :=
  (length_walk s (path v) z).trans (by gcongr; exact path_len _)

lemma hd_bound (v : Site) : (Local.hd v:ℝ) ≤ 2*‖triPoint 1 v‖ := by
  have ha := aLJ_pos
  have h := Local.hd_le_norm_ev v
  rw [ev_len] at h
  apply le_of_mul_le_mul_right _ ha
  have h₁ : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
  linarith only [h,mul_le_mul_of_nonneg_right h₁
    (mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) (Local.hd v)))]

variable [Fintype I]

lemma walk_ge (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000)
    (hb : Buffered P y) (hz : deep P y z.1 (4*N+8))
    (l : List (Fin 6)) (hl : l.length ≤ N) :
    (Local.hd (endpoint l):ℝ) ≤ 5*length y z.1 (walk s l z).1 := by
  rw [length,← mul_div_assoc,le_div_iff₀ aLJ_pos]
  rcases le_total (5*‖y (walk s l z).1-y z.1‖) (N*aLJ) with h|h
  · obtain ⟨t,ht,ht',e⟩ := reach s (hz.mono (by linarith : 2*(N:ℝ) ≤ 4*N+8)) h
    obtain ⟨f,hf⟩ := inverse s hs hq hb hz
    have he := hf t ht
    rw [ht',hf l hl] at he
    rw [show endpoint l = endpoint t from congrArg Prod.snd he]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (word_length _)) aLJ_pos.le).trans e
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((word_length _).trans hl))
    aLJ_pos.le).trans h

lemma move_ge (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000)
    (hb : Buffered P y) (hz : deep P y z.1 (4*N+8)) {v : Site} (hv : Local.hd v ≤ N) :
    (Local.hd v:ℝ) ≤ 5*length y z.1 (move s v z).1 := by
  simpa only [path_end,move] using walk_ge s hs hq hb hz _ ((path_len _).trans hv)

end LJ.Exp.Atlas
