import LJExp.Atlas.Matched

/-! # Matching directed physical bonds to intrinsic offsets

A collar proportional to the length suffices. The two endpoints need
not be matched in both orientations. Each matching is injective for a
fixed initial flag. We count the two complements independently.
-/

open Finset Set
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Gap Vibration
open Labels (Flag Stars)

variable {I : Type} {P K : I → Prop} {q n : ℝ} {y : I → Plane}
  {z : Flag I} {v w : NZ} {M : ℕ} (s : Stars P q y)

def valid (K : I → Prop) (y : I → Plane) (i : I) (v : NZ) :=
  deep K y i (20*Local.hd v.1+20)

def target (z : Flag I) (v : NZ) := (move s v.1 z).1

def used (K : I → Prop) (M : ℕ) (z : Flag I) :=
  ((cut M).filter (valid K y z.1)).image (target s z)

lemma valid.deep {i : I} (h : valid K y i v) (hp : ∀ i, ¬K i → ¬P i) :
    Atlas.deep P y i (4*Local.hd v.1+8) :=
  fun j hj => hp _ ((show Atlas.deep K y i (20*Local.hd v.1+20) from h).mono
    (by linarith : 4*(Local.hd v.1:ℝ)+8 ≤ 20*Local.hd v.1+20) j hj)

lemma hd_lower (v : NZ) : Vibration.rad v ≤ Local.hd v.1 := by
  have h := Local.norm_ev_le_hd v.1
  rw [ev_len,mul_comm aLJ] at h
  exact le_of_mul_le_mul_right h aLJ_pos

lemma target_le (z : Flag I) (v : NZ) :
    length y z.1 (target s z v) ≤ 4*Vibration.rad v := by
  refine (length_move s v.1 z).trans ?_
  unfold Vibration.rad; linarith only [hd_bound v.1]

lemma valid_of_long {i : I} (h : valid K y i v) (hle : Local.hd w.1 ≤ Local.hd v.1) :
    valid K y i w := by
  unfold valid at *
  exact h.mono (by gcongr)

variable [Fintype I] (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖)
  (hq : q ≤ 1/10000) (hp : ∀ i, ¬K i → ¬P i) (hb : Buffered P y)

include hs hq hp hb in
lemma target_ge (hv : valid K y z.1 v) :
    Vibration.rad v ≤ 5*length y z.1 (target s z v) :=
  (hd_lower v).trans (move_ge s hs hq hb (hv.deep hp) le_rfl)

include hs hq hp hb in
lemma target_ne (hv : valid K y z.1 v) : target s z v ≠ z.1 := by
  intro e
  have h := target_ge s hs hq hp hb hv
  rw [e,length,sub_self,norm_zero,zero_div,mul_zero] at h
  exact (rad_pos v).not_ge h

include hs hq hp hb in
lemma target_inj (z : Flag I) : Set.InjOn (target s z) {v | valid K y z.1 v} := by
  intro v hv w hw he
  apply Subtype.ext
  rcases le_total (Local.hd w.1) (Local.hd v.1) with h|h
  · exact move_injective s hs hq hb (valid.deep hv hp) (show Local.hd v.1 ≤ _ from le_rfl) h he
  exact move_injective s hs hq hb (valid.deep hw hp) h (show Local.hd w.1 ≤ _ from le_rfl) he

include hs hq hp in
omit [Fintype I] in
lemma target_cover {j : I} (hj : j ≠ z.1)
    (hM : 20 * length y z.1 j ≤ M)
    (h : deep K y z.1 (200 * length y z.1 j)) : j ∈ used s K M z := by
  let d := length y z.1 j
  let N := ⌈5*d⌉₊
  have hd : 1/2 ≤ d := length_ge hs hj
  have hl : 5*d ≤ N := Nat.le_ceil _
  have hu : (N:ℝ) < 5*d+1 := Nat.ceil_lt_add_one (by linarith)
  have hp' : deep P y z.1 (20*N+20) :=
    fun i hi => hp _ (h.mono (by change 20*(N:ℝ)+20 ≤ 200*d; linarith) i hi)
  obtain ⟨l,hl',he,hb'⟩ := reach s (hp'.mono (by linarith : 2*(N:ℝ) ≤ 20*N+20))
    (j := j) (by
      apply (div_le_iff₀ aLJ_pos).mp
      rw [mul_div_assoc]; exact hl)
  let a := endpoint l
  have ha : Local.hd a ≤ N := (word_length l).trans hl'
  have eq : move s a z = walk s l z :=
    path_independent s hs hq hp' ((path_len a).trans ha) hl' (path_end a)
  have hne : a ≠ 0 := by
    intro hz
    rw [hz,move_zero] at eq
    exact hj (he.symm.trans (congrArg Prod.fst eq.symm))
  let v : NZ := ⟨a,hne⟩
  refine mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_cut.mpr ?_,?_⟩,(congrArg Prod.fst eq).trans he⟩
  · have h₁ : (l.length:ℝ) ≤ 5*d := by
      unfold d length; rw [← mul_div_assoc,le_div_iff₀ aLJ_pos]; exact hb'
    exact (hd_lower v).trans ((Nat.cast_le.mpr (word_length l)).trans
      (by change 20*d ≤ M at hM; linarith))
  · unfold valid
    apply h.mono
    change 20*(Local.hd a:ℝ)+20 ≤ 200*d
    linarith only [Nat.cast_le (α := ℝ) |>.mpr ha,hu,hd]

def pinsOf (K : I → Prop) := univ.filter K

lemma shallow {j : I} (h : ¬deep K y z.1 (200 * length y z.1 j)) :
    outside 200 (pinsOf K) y z.1 j := by
  unfold deep at h
  push Not at h
  obtain ⟨i,hi,hk⟩ := h
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,hk⟩,?_⟩
  rw [length,mul_assoc,div_mul_cancel₀ _ aLJ_pos.ne',norm_sub_rev] at hi
  exact hi

include hs hq hp in
lemma unused {j : I} (hj : j ≠ z.1) (hM : 20 * length y z.1 j ≤ M)
    (h : j ∉ used s K M z) : outside 200 (pinsOf K) y z.1 j :=
  shallow (fun hd => h (target_cover s hs hq hp hj hM hd))

include hs in
lemma shallow_count (K : I → Prop) (v : NZ) :
    ((univ.filter (fun i : I => ¬valid K y i v)).card:ℝ) ≤
      60000 * Vibration.rad v^2 * Labels.kCount K := by
  let r := 20*(Local.hd v.1:ℝ)+20
  let S := univ.filter (fun i : I => ¬valid K y i v)
  have h₀ := aLJ_pos
  have hr : 0 < r := by unfold r; positivity
  have h := Exp.Finite.pack_union S y (half_pos h₀)
    (fun i _ j _ => hs i j) (mul_pos hr h₀).le (pinsOf K) y (by
      intro i hi
      have he := (mem_filter.mp hi).2
      unfold valid deep at he
      push Not at he
      obtain ⟨j,hj,hk⟩ := he
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,hk⟩,by rw [norm_sub_rev]; exact hj⟩)
  have he : (pinsOf K).card = Labels.kCount K := by rw [Labels.kCount,Fintype.card_subtype]; rfl
  rw [he,mul_comm,show 2*(r*aLJ)/(aLJ/2) = 4*r by field_simp; ring] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hv := rad_one v
  have ht : 1+4*r ≤ 241 * Vibration.rad v := by
    have hd : (Local.hd v.1:ℝ) ≤ 2*Vibration.rad v := hd_bound _
    unfold r; linarith
  linarith only [pow_le_pow_left₀ (by positivity) ht 2,sq_nonneg (Vibration.rad v)]

include hs in
theorem invalid_sum (K : I → Prop) (hn : 2 < n) (M : ℕ) :
    ∑ z : Flag I, ∑ v ∈ cut M, (if valid K y z.1 v then 0 else Vibration.wt n v) ≤
      360000 * weightSum n * Labels.kCount K := by
  rw [sum_comm]
  have h (v : NZ) : ∑ z : Flag I, (if valid K y z.1 v then 0 else Vibration.wt n v) ≤
      360000 * Vibration.rad v^(-n) * Labels.kCount K := by
    rw [Fintype.sum_prod_type]
    change (∑ i, ∑ _ : Fin 6, if valid K y i v then 0 else Vibration.wt n v) ≤ _
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
    simp_rw [← ite_not (valid K y _ v) (Vibration.wt n v) 0]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hr := rad_pos v
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (shallow_count hs K v) (wt_pos n v).le)
      (Nat.cast_nonneg _)).trans_eq ?_
    unfold Vibration.wt
    push_cast; field_simp; ring
  refine (sum_le_sum (fun v _ => h v)).trans ?_
  rw [← sum_mul,← mul_sum]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hh := (summable_rad hn).sum_le_tsum (cut M)
    (fun v _ => Real.rpow_nonneg (rad_pos v).le _)
  unfold weightSum
  linarith only [hh,show 0 ≤ ∑' v : NZ, Vibration.rad v^(-n) from
    tsum_nonneg fun v => Real.rpow_nonneg (rad_pos v).le _]

end LJ.Exp.Atlas
