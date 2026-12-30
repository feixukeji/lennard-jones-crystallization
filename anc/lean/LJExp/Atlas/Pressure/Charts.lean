import LJExp.Atlas.Pressure.Laws

/-! # Matching intrinsic coordinates to a torus on a deep square -/

open Filter Set MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation LJ.Exp.Euclidean
open Labels (Flag Stars)
open LJ.Low (Site)

variable {I J : Type} {P K : I → Prop} {y : I → Plane} {q R : ℝ}
  {M L : ℕ} {z : Flag I}

abbrev Square (L : ℕ) := ↥(Gap.box L)

lemma buffered (s : Stars P q y) : Buffered P y := by
  intro i hi j hj
  exact ⟨_,Labels.relax (s.near_ok j ⟨i,hi,hj.trans (by linarith [aLJ_pos])⟩) s.small⟩

lemma far_subset (hR : 0 ≤ R) (i : I) (hi : Gap.far K y R i) : K i := by
  by_contra h
  exact hi (Labels.center_near h hR)

lemma deep_far (hR : 0 ≤ R) {d : ℝ} (h : deep K y z.1 d) : deep (Gap.far K y R) y z.1 d :=
  fun i hi h' => h i hi (far_subset hR i h')

lemma hd_box {v : Site} (hv : v ∈ Gap.box L) : Local.hd v ≤ 2*L := by
  rw [Gap.mem_box] at hv
  unfold Local.hd; omega

lemma add_box {v w : Site} {N : ℕ} (hv : v ∈ Gap.box L) (hw : w ∈ Gap.box N) :
    v+w ∈ Gap.box (L+N) := by
  simp only [Gap.mem_box,Prod.fst_add,Prod.snd_add] at *
  omega

lemma mono_box {N : ℕ} (h : L ≤ N) : Gap.box L ⊆ Gap.box N := by
  intro v hv
  rw [Gap.mem_box] at hv ⊢
  omega

lemma norm_box {a : Site} (ha : a ∈ Gap.box L) : ‖triPoint 1 a‖ ≤ 2*(L:ℝ) := by
  have h := Local.norm_ev_le_hd a
  rw [Gap.ev_len] at h
  apply le_of_mul_le_mul_right _ aLJ_pos
  refine h.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd_box ha) aLJ_pos.le

lemma offset_inj [NeZero M] (hM : 16 * L ≤ M) :
    Function.Injective (fun a : Square L => offset M a.1) := by
  let e := (Gap.box L).equivFin.symm
  have h : Pinned.fits M (fun i => (e i).1) := by
    intro i j
    rw [Low.triPoint_sub']
    have hM' : 16*(L:ℝ) ≤ M := by exact_mod_cast hM
    exact (norm_sub_le _ _).trans (by linarith [norm_box (e i).2,norm_box (e j).2])
  have hi := Pinned.addr_inj (Subtype.val_injective.comp e.injective) h
  intro a b
  obtain ⟨i,rfl⟩ := e.surjective a
  obtain ⟨j,rfl⟩ := e.surjective b
  exact fun he => congrArg e (hi he)

def torChart [NeZero M] (hM : 16 * L ≤ M) : Chart (Square L) (Tor M) :=
  ⟨⟨_,offset_inj hM⟩,fun _ => LinearIsometryEquiv.refl ℝ Plane⟩

def field (s : Stars P q y) (z : Flag I) (x : I → Plane) (v : Site) :=
  Intrinsic.read x (Gap.move s v z)

def periodic (M : ℕ) (x : Tor M → Plane) (v : Site) := x (offset M v)

variable [Fintype I] [Fintype J] (s : Stars (Gap.far K y R) q y)
  (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000) (hR : 0 ≤ R)
  (hz : deep K y z.1 (100*L+40))

include hs hq hR hz in
lemma injective : Function.Injective (fun a : Square L => (Gap.move s a.1 z).1) := by
  intro a b h
  exact Subtype.ext (move_injective s hs hq (buffered s)
    ((deep_far hR hz).mono (d := 4*((2*L:ℕ):ℝ)+8) (by push_cast; linarith))
    (hd_box a.2) (hd_box b.2) h)

omit [Fintype I] in
include hz in
lemma free_at {a : Site} (ha : a ∈ Gap.box L) : ¬ K (Gap.move s a z).1 := by
  have h₁ := Gap.box_path ha
  have h₂ : ((Gap.path a).length:ℝ) ≤ 2*L := by exact_mod_cast h₁
  exact hz _ ((Gap.walk_dist s (Gap.path a) z).trans
    (mul_le_mul_of_nonneg_right (by linarith) aLJ_pos.le))

omit [Fintype I] in
include hs hq hR hz in
lemma compose_at {a v : Site} (ha : a ∈ Gap.box L) (hv : v ∈ Gap.box L) :
    Gap.move s v (Gap.move s a z) = Gap.move s (a+v) z :=
  compose s hs hq (N := 4*L) ((deep_far hR hz).mono (by push_cast; linarith))
    (by have := hd_box ha; have := hd_box hv; omega)

omit [Fintype I] in
include hs hq hR hz in
lemma field_sub (x : I → Plane) {a v : Site} (ha : a ∈ Gap.box L) (hv : v ∈ Gap.box L) :
    field s z x (a+v) - field s z x a = Intrinsic.step s x (Gap.move s a z) v := by
  rw [Intrinsic.step,compose_at s hs hq hR hz ha hv]; rfl

variable (e : J ↪ I) (T : (J → Plane) →L[ℝ] (I → Plane))
  (he : ∀ i, K i ↔ i ∉ Set.range e) (hT : ∀ x j, T x (e j) = x j)

omit [Fintype J] in
include hs hq hR hz he in
lemma exists_chart :
    ∃ E : Chart (Square L) J, (∀ a, e (E.index a) = (Gap.move s a.1 z).1) ∧
      ∀ a, E.frame a = (frame (Gap.move s a.1 z)).symm := by
  have h (a : Square L) : ∃ j, e j = (Gap.move s a.1 z).1 :=
    not_not.mp (mt (he _).mpr (free_at s hz a.2))
  choose f hf using h
  have hi : Function.Injective f := fun a b h' =>
    injective s hs hq hR hz ((hf a).symm.trans ((congrArg e h').trans (hf b)))
  exact ⟨⟨⟨f,hi⟩,fun a => (frame (Gap.move s a.1 z)).symm⟩,hf,fun _ => rfl⟩

omit [Fintype I] [Fintype J] in
include hT in
lemma chart_read {E : Chart (Square L) J}
    (hi : ∀ a, e (E.index a) = (Gap.move s a.1 z).1)
    (hf : ∀ a, E.frame a = (frame (Gap.move s a.1 z)).symm) (x : J → Plane) (a : Square L) :
    E.read x a = field s z (T x) a.1 := by
  rw [Chart.read,hf,field,read_eq,← hi,hT]; rfl

omit [Fintype I] [Fintype J] in
include hT in
lemma chart_put {E : Chart (Square L) J}
    (hi : ∀ a, e (E.index a) = (Gap.move s a.1 z).1)
    (hf : ∀ a, E.frame a = (frame (Gap.move s a.1 z)).symm) (w : Square L → Plane) (a : Square L) :
    field s z (T (E.put w)) a.1 = w a := by
  rw [← chart_read s e T hT hi hf,Chart.read,Chart.put_at,LinearIsometryEquiv.symm_apply_apply]

end LJ.Exp.Atlas.Pressure
