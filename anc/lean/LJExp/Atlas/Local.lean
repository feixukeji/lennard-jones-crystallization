import LJExp.Deformation.Intrinsic

/-! # Local consistency of transported flags

Only paths of length at most four are compared by small pointwise
errors. The radius of the later charts is independent of the tolerance.
-/

open Function
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Deformation.Gap
open Labels (Flag Stars)
open LJ.Low (Site)
open LJ.Local (lat)

variable {I : Type} {P : I → Prop} {q : ℝ} {y : I → Plane}
  {z w : Flag I} {i j : I} {D : ℝ} (s : Stars P q y)

def deep (P : I → Prop) (y : I → Plane) (i : I) (D : ℝ) :=
  ∀ j, ‖y j-y i‖ ≤ D*aLJ → ¬P j

lemma deep.center (h : deep P y i D) (hd : 0 ≤ D) : ¬ P i :=
  h i (by rw [sub_self,norm_zero]; exact mul_nonneg hd aLJ_pos.le)

lemma deep.mono (h : deep P y i D) {d : ℝ} (hd : d ≤ D) : deep P y i d :=
  fun _ hj => h _ (hj.trans (mul_le_mul_of_nonneg_right hd aLJ_pos.le))

lemma deep.step (h : deep P y i D) {d : ℝ} (hj : ‖y j-y i‖ + d*aLJ ≤ D*aLJ) :
    deep P y j d :=
  fun k hk => h _ ((norm_sub_le_norm_sub_add_norm_sub _ (y j) _).trans (by linarith))

lemma deep.walk (h : deep P y z.1 D) (l : List (Fin 6)) {d : ℝ}
    (hd : 2*l.length + d ≤ D) : deep P y (Gap.walk s l z).1 d :=
  h.step ((add_le_add (walk_dist s _ _) le_rfl).trans (by
    linarith only [mul_le_mul_of_nonneg_right hd aLJ_pos.le]))

lemma ray_direction (z : Flag I) : ray s z = y (Labels.nb s.f z.1 z.2)-y z.1 := by
  rw [ray,dest_nb,add_zero]

lemma ray_separated (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
    (hz : ¬P z.1) (he : z.1 = w.1) (hne : z ≠ w) :
    aLJ/2 ≤ ‖ray s z-ray s w‖ := by
  have i := (Labels.relax (s.fits z.1 (.inl hz)) s.small).injective'
  rw [ray_direction,ray_direction,← he,sub_sub_sub_cancel_right]
  exact hs _ _ (i.ne fun eq => hne (Prod.ext he eq))

private lemma lat_unit {x : Plane} (hx : 0 < ‖x‖) {v : Site} (hv : v ≠ 0) :
    ‖x‖ ≤ ‖lat x v‖ := by
  obtain ⟨U,_,hU⟩ := rotation hx
  have ha := aLJ_pos
  rw [hU,norm_smul,Real.norm_of_nonneg (by positivity),U.norm_map]
  have h₁ : aLJ ≤ ‖Local.ev v‖ := Low.norm_triPoint_pos ha hv
  exact le_trans (le_of_eq (div_mul_cancel₀ _ ha.ne').symm)
    (mul_le_mul_of_nonneg_left h₁ (by positivity))

def endpointState (z : Flag I) (l : List (Fin 6)) := (walk s l z, endpoint l)

theorem local_consistency (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
    (hq : q ≤ 1/10000) (hz : deep P y z.1 8)
    {l r : List (Fin 6)} (hl : l.length ≤ 4) (hr : r.length ≤ 4) :
    ((walk s l z).1 = (walk s r z).1 ∨ endpoint l = endpoint r) →
      endpointState s z l = endpointState s z r := by
  have ha := aLJ_pos
  have good (t : List (Fin 6)) (ht : t.length ≤ 4) :
      ∀ i, ‖y i-y z.1‖ ≤ 2*t.length*aLJ → ¬P i :=
    hz.mono (by have : (t.length:ℝ) ≤ 4 := by exact_mod_cast ht
                linarith)
  have near (t : List (Fin 6)) (ht : t.length ≤ 4) :
      ‖ray s (walk s t z)-ray s z‖ ≤ aLJ/10 ∧
      ‖y (walk s t z).1-y z.1-lat (ray s z) (endpoint t)‖ ≤ aLJ/10 := by
    obtain ⟨h₁,h₂⟩ := walk_approx s t (good t ht)
    have ht' : (t.length:ℝ) ≤ 4 := by exact_mod_cast ht
    constructor
    · refine h₁.trans ?_
      linarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul hq ht' (Nat.cast_nonneg _) (by norm_num)) ha.le,ha]
    refine h₂.trans ?_
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul hq (pow_le_pow_left₀ (Nat.cast_nonneg _) ht' 2)
        (sq_nonneg _) (by norm_num)) ha.le,ha]
  obtain ⟨a,b⟩ := near l hl
  obtain ⟨c,d⟩ := near r hr
  have hu := (norm_sub_le _ _).trans (add_le_add b d)
  intro he
  have same : (walk s l z).1 = (walk s r z).1 := by
    rcases he with he|he
    · exact he
    rw [he,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at hu
    exact by_contra fun ne => by linarith only [hu,ha,hs _ _ ne]
  have flag : walk s l z = walk s r z := by
    by_contra ne
    have h := ray_separated s hs (good l hl _ (walk_dist s l z)) same ne
    have h' := (norm_sub_le _ _).trans (add_le_add a c)
    rw [sub_sub_sub_cancel_right] at h'
    linarith only [h,h',ha]
  refine Prod.ext flag ?_
  change endpoint l = endpoint r
  by_contra he'
  rw [same,sub_sub_sub_cancel_left,← Local.lat_sub] at hu
  have h₁ : aLJ/2 ≤ ‖ray s z‖ := hs _ _ ((star s (hz.center (by norm_num))).ne 0)
  have h₂ := lat_unit ((half_pos ha).trans_le h₁) (sub_ne_zero.mpr (Ne.symm he'))
  linarith only [hu,h₁,h₂,ha]

abbrev State (I : Type) := Flag I × Site

def go (X : State I) (l : List (Fin 6)) : State I :=
  (walk s l X.1,X.2 + endpoint l)

lemma go_nil (X : State I) : go s X [] = X := by simp [go,walk,endpoint]

lemma go_append (X : State I) (l r : List (Fin 6)) :
    go s (go s X l) r = go s X (r++l) := by
  simp only [go,walk_append,end_append,Prod.mk.injEq,true_and]
  abel

def advance (X : State I) (j : I) :=
  if h : ∃ l : List (Fin 6), l.length ≤ 1 ∧ (walk s l X.1).1 = j then go s X h.choose
  else X

lemma exists_step (hi : ¬P z.1) (hj : ‖y j-y z.1‖ ≤ 13/10*aLJ) :
    ∃ l : List (Fin 6), l.length ≤ 1 ∧ (walk s l z).1 = j := by
  by_cases h : j = z.1
  · exact ⟨[],by decide,h.symm⟩
  obtain ⟨k,hk⟩ := (star s hi).cover j h hj
  exact ⟨[k],le_rfl,hk⟩

lemma advance_base (X : State I) (hi : ¬P X.1.1) (hj : ‖y j-y X.1.1‖ ≤ 13/10*aLJ) :
    (advance s X j).1.1 = j := by
  have h := exists_step s hi hj
  rw [advance,dite_eq_left h]
  exact h.choose_spec.2

lemma advance_eq (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
    (hq : q ≤ 1/10000) (X : State I) (hz : deep P y X.1.1 8)
    (hj : ‖y j-y X.1.1‖ ≤ 13/10*aLJ) {l : List (Fin 6)}
    (hl : l.length ≤ 4) (he : (walk s l X.1).1 = j) : advance s X j = go s X l := by
  have h := exists_step s (hz.center (by norm_num)) hj
  rw [advance,dite_eq_left h]
  have e := local_consistency s hs hq hz (h.choose_spec.1.trans (by decide)) hl
    (Or.inl (h.choose_spec.2.trans he.symm))
  exact congrArg (fun Y : State I => (Y.1,X.2+Y.2)) e

lemma triangle (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
    (hq : q ≤ 1/10000) (X : State I) (hz : deep P y X.1.1 8)
    {k : I} (ha : ‖y j-y X.1.1‖ ≤ 13/10*aLJ) (hb : ‖y k-y j‖ ≤ 13/10*aLJ)
    (hc : ‖y k-y X.1.1‖ ≤ 13/10*aLJ) : advance s (advance s X j) k = advance s X k := by
  have a := exists_step s (hz.center (by norm_num)) ha
  have hj := hz j (ha.trans (by linarith [aLJ_pos]))
  have b := exists_step s (z := walk s a.choose X.1) (j := k)
    (by rw [a.choose_spec.2]; exact hj) (by rw [a.choose_spec.2]; exact hb)
  conv_lhs => arg 2; rw [advance,dite_eq_left a]
  change ∃ l : List (Fin 6), l.length ≤ 1 ∧ (walk s l (go s X a.choose).1).1 = k at b
  rw [advance,dite_eq_left b,go_append]
  exact (advance_eq s hs hq X hz hc (l := b.choose ++ a.choose)
    (by rw [List.length_append]; have := a.choose_spec.1; have := b.choose_spec.1; omega)
    (by rw [walk_append]; exact b.choose_spec.2)).symm

end LJ.Exp.Atlas
