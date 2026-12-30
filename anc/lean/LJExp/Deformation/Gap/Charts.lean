import LJExp.Deformation.Gap.Flags

/-! # Finite charts for the averaging argument

All walks of a bounded length from a common flag are compared in one
rotation. No relation between rotations at distinct starting flags is needed.
-/

open Finset
noncomputable section
namespace LJ.Exp.Deformation.Gap
open LJ LJ.Low
open LJ.Local (eu cross hd lat ev)
open Labels (Flag Stars near)

variable {I : Type} {y u : I → Plane} {K : I → Prop} {q ε : ℝ} {L : ℕ}

abbrev Rotation := Plane ≃ₗᵢ[ℝ] Plane
def positive (U : Rotation) := ∀ a b : Plane, cross (U a) (U b) = cross a b

lemma rotation {g : Plane} (hg : 0 < ‖g‖) :
    ∃ U : Rotation, positive U ∧ ∀ v, lat g v = (‖g‖ / aLJ) • U (ev v) := by
  let h := ‖g‖⁻¹ • g
  have hh : ‖h‖ = 1 := by
    unfold h
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hg.ne']
  refine ⟨Local.frame _ hh,fun a b => ?_,fun p => ?_⟩
  · have h₁ : h 0 ^ 2 + h 1 ^ 2 = 1 := by rw [← norm_two,hh,one_pow]
    simp only [Local.frame_apply,cross,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
      Local.rotJ_apply0,Local.rotJ_apply1]
    linear_combination (a 0*b 1 - a 1*b 0)*h₁
  · have ha := aLJ_pos
    rw [Local.frame_apply, Local.ev_apply0, Local.ev_apply1, Local.lat, Local.rot6_eq]
    unfold h
    rw [map_smul]
    simp only [smul_add,smul_smul]
    have e₁ : ‖g‖ / aLJ * (aLJ * ((p.1:ℝ) + p.2/2) * ‖g‖⁻¹) = p.1 + p.2*(1/2:ℝ) := by
      field_simp
    have e₂ : ‖g‖ / aLJ * (aLJ * (√3/2*(p.2:ℝ)) * ‖g‖⁻¹) = p.2*(√3/2) := by
      field_simp
    rw [e₁,e₂,add_smul]
    abel

lemma path_norm (l : List (Fin 6)) : ‖ev (endpoint l)‖ ≤ l.length * aLJ := by
  induction l with
  | nil => simp [endpoint,Local.ev,show triPoint aLJ 0 = 0 by ext i; fin_cases i <;> simp [triPoint]]
  | cons k l ih =>
    rw [show endpoint (k::l) = eu k + endpoint l from rfl,Local.ev_add,List.length_cons,
      Nat.cast_succ]
    exact (norm_add_le _ _).trans (by rw [Local.norm_ev_unit (Local.eu_mem k)]; linarith)

lemma ev_len (v : Site) : ‖ev v‖ = ‖triPoint 1 v‖ * aLJ := by
  change ‖triPoint aLJ v‖ = _
  rw [Local.triPoint_smul,norm_smul,Real.norm_of_nonneg aLJ_pos.le,mul_comm]

lemma walk_append {P : I → Prop} (s : Stars P q y) (l t : List (Fin 6)) (z : Flag I) :
    walk s (l ++ t) z = walk s l (walk s t z) := by
  induction l with
  | nil => rfl
  | cons k l ih => simp only [List.cons_append,walk,Equiv.trans_apply,ih]

lemma end_append (l t : List (Fin 6)) : endpoint (l++t) = endpoint l + endpoint t := by
  simp [endpoint]

abbrev System (K : I → Prop) (y : I → Plane) (q : ℝ) (L : ℕ) :=
  Stars (far K y (8*L)) q y

def aligned (s : System K y q L) (z : Flag I) (U : Rotation) (ε : ℝ) :=
  ∀ l : List (Fin 6), l.length ≤ L →
    ‖y (walk s l z).1 - y z.1 - U (ev (endpoint l))‖ ≤ ε * aLJ ∧
      ¬ far K y (8*L) (walk s l z).1

lemma far_locked (s : System K y q L) (hu : Labels.Locked K u) {z : Flag I}
    (h : ¬near y K (4*L) z.1) {l : List (Fin 6)} (hl : l.length ≤ L)
    {i : I} (hi : ‖y i-y (walk s l z).1‖ ≤ (L:ℝ)*aLJ) : u i = 0 := by
  apply hu
  by_contra he
  refine h ⟨i,he,(norm_sub_le_norm_sub_add_norm_sub _ (y (walk s l z).1) _).trans ?_⟩
  rw [norm_sub_rev (y z.1),norm_sub_rev _ (y i)]
  have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl : (l.length:ℝ) ≤ L) aLJ_pos.le
  linarith only [hi,h₁,walk_dist s l z,mul_nonneg (Nat.cast_nonneg L) aLJ_pos.le]

lemma far_zero (s : System K y q L) (hu : Labels.Locked K u) {z : Flag I}
    (h : ¬near y K (4*L) z.1) {l : List (Fin 6)} (hl : l.length ≤ L) :
    u (walk s l z).1 = 0 :=
  far_locked s hu h hl (by rw [sub_self,norm_zero]; exact mul_nonneg (Nat.cast_nonneg _) aLJ_pos.le)

lemma make_chart (s : System K y q L) (hq : 0 < q)
    (hsmall : 4*q*(L:ℝ)^2 + q*L ≤ ε) (z : Flag I) :
    ∃ U : Rotation, positive U ∧ (near y K (4*L) z.1 → aligned s z U ε) := by
  by_cases hn : near y K (4*L) z.1
  case neg => exact ⟨LinearIsometryEquiv.refl ℝ Plane,fun _ _ => rfl,fun h => (hn h).elim⟩
  have ha := aLJ_pos
  have free (i : I) (hi : ‖y i-y z.1‖ ≤ 2*L*aLJ) : ¬ far K y (8*L) i := by
    obtain ⟨j,hj,hij⟩ := hn
    apply not_not.mpr
    exact ⟨j,hj,(norm_sub_le_norm_sub_add_norm_sub _ (y z.1) _).trans (by
      linarith [mul_nonneg (Nat.cast_nonneg L) ha.le])⟩
  have hh := star s (z := z) (free z.1 (by rw [sub_self,norm_zero]; positivity))
  let g := ray s z
  have hg : 0 < ‖g‖ := lt_of_lt_of_le (by positivity : (0:ℝ) < 98/100*aLJ)
    (Labels.sep hh s.small (hh.ne 0))
  obtain ⟨U,hU,hG⟩ := rotation hg
  have hd : |‖g‖-aLJ| ≤ q*aLJ := by
    have he : |‖g‖^2-aLJ^2| ≤ q*aLJ^2 := hh.len 0
    rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos hg ha)] at he
    apply le_of_mul_le_mul_right _ ha
    linarith only [he,mul_nonneg (abs_nonneg (‖g‖-aLJ)) hg.le]
  refine ⟨U,hU,fun _ l hl => ?_⟩
  have hle : (l.length:ℝ) ≤ L := by exact_mod_cast hl
  have hstep (i) (hi : ‖y i-y z.1‖ ≤ 2*l.length*aLJ) := free i (hi.trans (by gcongr))
  refine ⟨?_,hstep _ (walk_dist s l z)⟩
  have h₁ := (walk_approx s l hstep).2
  have h₂ : ‖lat g (endpoint l) - U (ev (endpoint l))‖ ≤ q*L*aLJ := by
    rw [hG,show (‖g‖/aLJ) • U (ev (endpoint l)) - U (ev (endpoint l)) =
      ((‖g‖-aLJ)/aLJ) • U (ev (endpoint l)) by rw [sub_div,div_self ha.ne',sub_smul,one_smul],
      norm_smul,U.norm_map,Real.norm_eq_abs,abs_div,abs_of_pos ha]
    refine (mul_le_mul (div_le_div_of_nonneg_right hd ha.le)
      ((path_norm l).trans (mul_le_mul_of_nonneg_right hle ha.le)) (norm_nonneg _)
        (by positivity)).trans_eq ?_
    field_simp
  refine (norm_sub_le_norm_sub_add_norm_sub _ (lat g (endpoint l)) _).trans ?_
  have h₃ : 4*q*aLJ*(l.length:ℝ)^2 ≤ 4*q*aLJ*(L:ℝ)^2 := by gcongr
  exact (add_le_add (h₁.trans h₃) h₂).trans (by linarith only [mul_le_mul_of_nonneg_right hsmall ha.le])

lemma aligned.unique {s : System K y q L} {z : Flag I} {U : Rotation}
    (h : aligned s z U ε) (he : ε ≤ 1/10)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
    {l t : List (Fin 6)} (hl : l.length ≤ L) (ht : t.length ≤ L)
    (heq : endpoint l = endpoint t) : (walk s l z).1 = (walk s t z).1 := by
  by_contra hne
  have ha := (h l hl).1
  rw [heq] at ha
  have h₁ := (norm_sub_le _ _).trans (add_le_add ha (h t ht).1)
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at h₁
  linarith only [hs _ _ hne,h₁,mul_le_mul_of_nonneg_right he aLJ_pos.le,aLJ_pos]

end LJ.Exp.Deformation.Gap
