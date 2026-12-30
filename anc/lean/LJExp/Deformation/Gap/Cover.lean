import LJExp.Deformation.Gap.Window

/-! # Identifying the short physical pairs inside each averaging window -/

open Finset Filter Topology
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation.Gap
open LJ LJ.Low Vibration
open LJ.Local (ev)
open Labels (Flag)

variable {I : Type} {u y : I → Plane} {K : I → Prop} {q ε : ℝ}
  {M N : ℕ} [NeZero M] {s : System K y q (depth M N)} {z : Flag I} {U : Rotation}

def clear (N : ℕ) (ε : ℝ) :=
  ∀ v ∈ box (N+4), 2*ε < |‖triPoint 1 v‖ - (N:ℝ)/4|

lemma clear_small (j : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, clear (4*j+2) ε := by
  let N := 4*j+2
  have h (v : Site) : ‖triPoint 1 v‖ ≠ (N:ℝ)/4 := by
    intro he
    have hh := norm_triPoint_sq 1 v
    rw [he,one_pow,one_mul] at hh
    have h₁ : (N:ℝ)^2 = 16 * (OAI.SharpPlanar.hexNat v : ℝ) := by linarith
    have h₂ : N^2 = 16 * OAI.SharpPlanar.hexNat v := by exact_mod_cast h₁
    unfold N at h₂
    ring_nf at h₂
    omega
  have ht : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ v : ↥(box (N+4)), 2*ε < |‖triPoint 1 v.1‖ - (N:ℝ)/4| := by
    refine eventually_all.mpr fun v => ?_
    exact (continuousAt_const.mul continuousAt_id).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using abs_pos.mpr (sub_ne_zero.mpr (h v.1))))
  exact ht.mono fun _ he v hv => he ⟨v,hv⟩

def root (s : System K y q (depth M N)) (i : Tor M) := move s (anchor i)

lemma close_move (h : aligned s z U ε) (hN : 4 ≤ N) (i : Tor M)
    {v : Site} (hv : v ∈ box (N+4)) :
    let b := root s i z
    let j := (move s v b).1
    ‖y j-y b.1 - U (ev v)‖ ≤ 2*ε*aLJ ∧ ¬far K y (8*depth M N) j := by
  have hl : (path v ++ path (anchor i)).length ≤ depth M N := by
    rw [List.length_append,depth]
    have := anchor_len i
    have := box_path hv
    omega
  obtain ⟨ha,hb⟩ := h _ hl
  have hc := (h (path (anchor i)) ((anchor_len i).trans (by unfold depth; omega))).1
  rw [walk_append,end_append,path_end,Local.ev_add,map_add] at ha
  rw [walk_append] at hb
  refine ⟨?_,hb⟩
  have hd := (norm_sub_le _ _).trans (add_le_add ha hc)
  convert hd using 1
  · congr 1
    unfold root move
    abel
  · ring

lemma close_length (h : aligned s z U ε) (hN : 4 ≤ N) (i : Tor M)
    {v : Site} (hv : v ∈ box (N+4)) :
    let b := root s i z
    |length y b.1 (move s v b).1 - ‖triPoint 1 v‖| ≤ 2*ε := by
  intro b
  have h₁ := (abs_norm_sub_norm_le _ _).trans (close_move h hN i hv).1
  rw [U.norm_map,ev_len] at h₁
  rw [length,div_sub' aLJ_pos.ne',abs_div,abs_of_pos aLJ_pos,div_le_iff₀ aLJ_pos,mul_comm aLJ]
  exact h₁

lemma move_inj (h : aligned s z U ε) (he : ε ≤ 1/10) (hN : 4 ≤ N) (i : Tor M) :
    Set.InjOn (fun v => (move s v (root s i z)).1) (box (N+4)) := by
  intro v hv w hw hvw
  have h₁ := (close_move h hN i hv).1
  have h₂ := (close_move h hN i hw).1
  dsimp only at hvw
  rw [hvw] at h₁
  have h₃ := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  rw [sub_sub_sub_cancel_left,← map_sub,U.norm_map,← Local.ev_sub] at h₃
  by_contra hne
  have h₄ : aLJ ≤ ‖ev (w-v)‖ := norm_triPoint_pos aLJ_pos (sub_ne_zero.mpr (Ne.symm hne))
  linarith only [h₄,h₃,aLJ_pos,mul_le_mul_of_nonneg_right he aLJ_pos.le]

lemma move_zero (s : Labels.Stars K q y) (z : Flag I) : move s 0 z = z := by
  have h : path 0 = [] := List.length_eq_zero_iff.mp
    (Nat.eq_zero_of_le_zero ((path_len _).trans (by decide)))
  rw [move,h]; rfl

lemma enlarged {v : NZ} (hv : v ∈ cut N) : v.1 ∈ box (N+4) := by
  apply box_cut
  rw [mem_cut]
  exact (mem_cut.mp hv).trans (by push_cast; linarith)

lemma clear_iff (h : aligned s z U ε) (hN : 4 ≤ N) (hc : clear N ε) (i : Tor M)
    {v : Site} (hv : v ∈ box (N+4)) :
    length y (root s i z).1 (move s v (root s i z)).1 ≤ (N:ℝ)/4 ↔
      ‖triPoint 1 v‖ ≤ (N:ℝ)/4 := by
  obtain ⟨a,b⟩ := abs_le.mp (close_length h hN i hv)
  rcases lt_abs.mp (hc _ hv) with h'|h' <;> constructor <;> intro <;> linarith

lemma cover (h : aligned s z U ε) (he : ε ≤ 1/10) (hN : 4 ≤ N) (hc : clear N ε)
    (i : Tor M) {j : I} (hj : j ≠ (root s i z).1)
    (hij : length y (root s i z).1 j ≤ (N:ℝ)/4) :
    ∃ v ∈ cut N, (move s v.1 (root s i z)).1 = j := by
  let b := root s i z
  let d := y j - y b.1
  have ha := aLJ_pos
  obtain ⟨v,hv⟩ := exists_near ha (U.symm d)
  rw [← U.norm_map, map_sub,U.apply_symm_apply] at hv
  have hd : ‖d‖ ≤ (N:ℝ)/4*aLJ := (div_le_iff₀ ha).mp hij
  have hbox : v ∈ box (N+4) := by
    by_cases hz : v = 0
    · simp [hz,mem_box]; omega
    refine box_cut (v := ⟨v,hz⟩) (mem_cut.mpr ?_)
    have ht := norm_sub_norm_le (U (ev v)) d
    rw [U.norm_map,ev_len,norm_sub_rev (U (ev v)) d] at ht
    change ‖d - U (ev v)‖ ≤ _ at hv
    apply le_of_mul_le_mul_right _ ha
    change ‖triPoint 1 v‖ * _ ≤ _
    push_cast
    linarith only [hd,ha,ht,hv]
  obtain ⟨h₁,h₂⟩ := close_move h hN i hbox
  have heq : (move s v b).1 = j := by
    by_contra hne
    have hs := Labels.sep (star s (z := move s v b) h₂) s.small (Ne.symm hne)
    have ht := (norm_sub_le _ _).trans (add_le_add hv h₁)
    unfold d at ht
    change ‖(y j-y b.1-U (ev v))-(y (move s v b).1-y b.1-U (ev v))‖ ≤ _ at ht
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at ht
    linarith only [hs,ht,ha,mul_le_mul_of_nonneg_right he ha.le]
  have hn : v ≠ 0 := by
    rintro rfl
    rw [move_zero] at heq
    exact hj heq.symm
  refine ⟨⟨v,hn⟩,mem_cut.mpr ((clear_iff h hN hc i hbox).mp ?_),heq⟩
  rwa [← heq] at hij

lemma reindex_row [Fintype I] [DecidableEq I]
    (h : aligned s z U ε) (he : ε ≤ 1/10) (hN : 4 ≤ N) (hc : clear N ε)
    (i : Tor M) (G : I → ℝ) :
    let b := root s i z
    (∑ v ∈ cut N, G (move s v.1 b).1) =
      ∑ j ∈ univ.erase b.1, if length y b.1 j ≤ (N:ℝ)/4 then G j else 0 := by
  intro b
  rw [← sum_filter]
  refine sum_bij (fun v _ => (move s v.1 b).1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,
      (clear_iff h hN hc i (enlarged hv)).mpr (mem_cut.mp hv)⟩
    intro heq
    exact v.2 (move_inj h he hN i (enlarged hv) (show (0 : Site) ∈ box (N+4) by simp [mem_box]; omega)
      (by simpa only [move_zero] using heq))
  · intro v hv w hw h'
    exact Subtype.ext (move_inj h he hN i (enlarged hv) (enlarged hw) h')
  · intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨v,hv,hjv⟩ := cover h he hN hc i (mem_erase.mp hj).1 hj'
    exact ⟨v,hv,hjv⟩

end LJ.Exp.Deformation.Gap
