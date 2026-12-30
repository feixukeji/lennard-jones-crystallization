import LJExp.Atlas.Pressure.Turn

/-! # Identical short forces on the common square

Each of the six starting flags gives one copy of the same bond sum after
rotating the offsets. Compact support of the test ensures that incoming
as well as outgoing bonds occur in this reindexing.
-/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation LJ.Exp.Euclidean
open LJ.Low (Site)
open Labels (Flag Stars)

variable {I J : Type} [Fintype I] [Fintype J] {y : I → Plane} {q R : ℝ}
  {P K : I → Prop} {M N L : ℕ} {z : Flag I}
  {m n κ β ℓ : ℝ} {χ : ℝ → ℝ}

def localWork (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (N L : ℕ) (X W : Site → Plane) :=
  ∑ a : Square (2*L), ∑ v ∈ cut N, work m n χ κ β ℓ v (X (a.1+v.1)-X a.1) (W (a.1+v.1)-W a.1)

def graphWork (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (s : Stars P q y)
    (b : Finset NZ) (x d : I → Plane) :=
  1/12 * ∑ r, ∑ v ∈ b, work m n χ κ β ℓ v (Intrinsic.step s x r v.1) (Intrinsic.step s d r v.1)

def torWork [NeZero M] (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ)
    (b : Finset NZ) (x d : Tor M → Plane) :=
  1/2 * ∑ v ∈ b, ∑ i, work m n χ κ β ℓ v (diff x v.1 i) (diff d v.1 i)

def supported (L : ℕ) (W : Site → Plane) := ∀ a, W a ≠ 0 → a ∈ Gap.box L
def restrict (L : ℕ) (W : Site → Plane) (a : Square L) := W a.1

lemma sub_box {a v : Site} (ha : a ∈ Gap.box L) (hv : v ∈ Gap.box L) :
    a-v ∈ Gap.box (2*L) := by
  simp only [Gap.mem_box,Prod.fst_sub,Prod.snd_sub] at *
  omega

lemma outer_box {a v : Site} (ha : a ∈ Gap.box (2*L)) (hv : v ∈ Gap.box L) :
    a+v ∈ Gap.box (3*L) := (mono_box (by omega : 2*L+L ≤ 3*L)) (add_box ha hv)

omit [Fintype J] in
lemma put_support {E : Chart (Square (3*L)) J} {W : Site → Plane} (hw : supported L W)
    {i : J} (hi : E.put (restrict _ W) i ≠ 0) :
    ∃ a : Square (3*L), a.1 ∈ Gap.box L ∧ E.index a = i := by
  have h : i ∈ Set.range E.index := by
    by_contra h'
    exact hi (E.put_out _ h')
  obtain ⟨a,rfl⟩ := h
  refine ⟨a,hw _ fun h => hi ?_,rfl⟩
  rw [Chart.put_at,restrict,h,map_zero]

lemma work_zero (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (v : NZ) (x : Plane) :
    work m n χ κ β ℓ v x 0 = 0 := map_zero _

set_option maxHeartbeats 600000 in
lemma tor_match [NeZero M] (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ)
    (hM : 16*(3*L) ≤ M) (hN : N ≤ L)
    (x : Tor M → Plane) {W : Site → Plane} (hw : supported L W) :
    torWork m n χ κ β ℓ (cut N) x ((torChart hM).put (restrict _ W)) =
      1/2 * localWork m n χ κ β ℓ N L (periodic M x) W := by
  let d := (torChart hM).put (restrict _ W)
  have he (a) (ha : a ∈ Gap.box (3*L)) : d (offset M a) = W a :=
    (torChart hM).put_at (restrict _ W) ⟨a,ha⟩
  have hp {i} (hi : d i ≠ 0) : ∃ a ∈ Gap.box L, offset M a = i := by
    obtain ⟨a,ha,h⟩ := put_support (E := torChart hM) hw hi
    exact ⟨a.1,ha,h⟩
  have h₂ : 16*(2*L) ≤ M := by omega
  unfold torWork localWork
  apply congrArg ((1/2:ℝ) * ·)
  rw [sum_comm]
  symm
  refine Fintype.sum_of_injective (fun a : Square (2*L) => offset M a.1) (offset_inj h₂) _ _ ?_ ?_
  · intro i hi
    have hz : d i = 0 := by
      by_contra h
      obtain ⟨a,ha,h⟩ := hp h
      exact hi ⟨⟨a,mono_box (by omega : L ≤ 2*L) ha⟩,h⟩
    refine sum_eq_zero fun v hv => ?_
    have hv' : v.1 ∈ Gap.box L := mono_box hN (Gap.box_cut hv)
    have hj : d (i+offset M v.1) = 0 := by
      by_contra h
      obtain ⟨a,ha,h⟩ := hp h
      refine hi ⟨⟨a-v.1,sub_box ha hv'⟩,?_⟩
      apply add_right_cancel (b := offset M v.1)
      change offset M (a-v.1) + _ = _
      rw [← offset_add,sub_add_cancel,h]
    change work _ _ _ _ _ _ _ _ (d _ - d _) = 0
    rw [hj,hz,sub_zero,work_zero]
  intro a
  refine sum_congr rfl fun v hv => ?_
  have hv' : v.1 ∈ Gap.box L := mono_box hN (Gap.box_cut hv)
  change _ = work _ _ _ _ _ _ _ (diff x _ (offset M a.1)) (diff d _ (offset M a.1))
  rw [diff,diff,← offset_add,he _ (outer_box a.2 hv'),he _ (mono_box (by omega) a.2)]
  rfl

variable (s : Stars (Gap.far K y R) q y)
  (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000) (hR : 0 ≤ R)
  (hz : deep K y z.1 (100*(3*L:ℕ)+40))

def flagAt (s : Stars P q y) (z : Flag I) (a : Site) (k : Fin 6) :=
  Labels.turn k (Gap.move s a z)

include hs hq hR hz in
lemma flags_inj :
    Function.Injective (fun t : Square (2*L) × Fin 6 => flagAt s z t.1.1 t.2) := by
  rintro ⟨a,k⟩ ⟨b,j⟩ h
  have e : a = b := by
    have hz' := hz.mono (d := 100*((2*L:ℕ):ℝ)+40) (by push_cast; linarith)
    have h' := congrArg Prod.fst h
    exact injective s hs hq hR hz' h'
  subst b
  exact Prod.ext rfl (add_left_cancel (a := (Gap.move s a.1 z).2) (congrArg Prod.snd h))

variable (e : J ↪ I) (T : (J → Plane) →L[ℝ] (I → Plane))
  (he : ∀ i, K i ↔ i ∉ Set.range e) (hT : ∀ x j, T x (e j) = x j)
  (ht : ∀ x, Labels.Locked K (T x))
  (E : Chart (Square (3*L)) J)
  (hi : ∀ a, e (E.index a) = (Gap.move s a.1 z).1)
  (hf : ∀ a, E.frame a = (frame (Gap.move s a.1 z)).symm)

omit [Fintype I] [Fintype J] in
include he ht hi hT in
lemma graph_support {W : Site → Plane} (hw : supported L W) {r : Flag I}
    (hr : Intrinsic.read (T (E.put (restrict _ W))) r ≠ 0) :
    ∃ a ∈ Gap.box L, ∃ k : Fin 6, flagAt s z a k = r := by
  have h : T (E.put (restrict _ W)) r.1 ≠ 0 := fun h => hr (Intrinsic.read_zero h)
  have hr' : r.1 ∈ Set.range e := by
    by_contra h'
    exact h (ht _ _ ((he _).mpr h'))
  obtain ⟨j,hj⟩ := hr'
  have h' : E.put (restrict _ W) j ≠ 0 := by rwa [← hT (E.put (restrict _ W)) j,hj]
  obtain ⟨a,ha,rfl⟩ := put_support hw h'
  have eq := (hi a).symm.trans hj
  exact ⟨a.1,ha,r.2-(Gap.move s a.1 z).2,Prod.ext eq (add_sub_cancel _ _)⟩

omit [Fintype I] [Fintype J] in
include hs hq hR hz he ht hi hT in
lemma outside_match {W : Site → Plane} (hw : supported L W)
    {r : Flag I} (hr : r ∉ Set.range (fun t : Square (2*L) × Fin 6 => flagAt s z t.1.1 t.2))
    {v : NZ} (hv : v ∈ cut L) :
    Intrinsic.step s (T (E.put (restrict _ W))) r v.1 = 0 := by
  let d := T (E.put (restrict _ W))
  have h₁ : Intrinsic.read d r = 0 := by
    by_contra h
    obtain ⟨a,ha,k,hk⟩ := graph_support s e T he hT ht E hi hw h
    exact hr ⟨(⟨a,mono_box (by omega : L ≤ 2*L) ha⟩,k),hk⟩
  have h₂ : Intrinsic.read d (Gap.move s v.1 r) = 0 := by
    by_contra h
    obtain ⟨a,ha,k,hk⟩ := graph_support s e T he hT ht E hi hw h
    have hm := sub_box ha (Gap.box_cut (spin_mem hv k))
    refine hr ⟨(⟨_,hm⟩,k),?_⟩
    apply (Gap.move s v.1).injective
    change Gap.move s v.1 (Labels.turn k (Gap.move s (a-(spinNZ k v).1) z)) = _
    rw [turned_move s hs hq hR hz k hm hv,sub_add_cancel]
    exact hk
  exact sub_eq_zero.mpr (h₂.trans h₁.symm)

omit [Fintype I] [Fintype J] in
include hs hq hR hz in
lemma turned_step (x : I → Plane) (k : Fin 6) {a : Site} (ha : a ∈ Gap.box (2*L))
    {v : NZ} (hv : v ∈ cut L) :
    Intrinsic.step s x (flagAt s z a k) v.1 =
      Local.rp (-k : Fin 6).val (field s z x (a+(spinNZ k v).1) - field s z x a) := by
  rw [flagAt,Intrinsic.step,turned_move s hs hq hR hz k ha hv,Intrinsic.read_turn,
    Intrinsic.read_turn,Local.rp_sub]
  rfl

omit [Fintype J] in
include hs hq hR hz he ht hi hT hf in
theorem graph_match (m n : ℝ) (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8)
    (hb : 0 < β) (hl : 0 < ℓ) (hN : N ≤ L) (x : I → Plane)
    {W : Site → Plane} (hw : supported L W) :
    graphWork m n χ κ β ℓ s (cut N) x (T (E.put (restrict _ W))) =
    1/2 * localWork m n χ κ β ℓ N L (field s z x) W := by
  let d := T (E.put (restrict _ W))
  let f := fun r => ∑ v ∈ cut N, work m n χ κ β ℓ v
    (Intrinsic.step s x r v.1) (Intrinsic.step s d r v.1)
  let g := fun a : Square (2*L) => fun v : NZ =>
    work m n χ κ β ℓ v (field s z x (a.1+v.1)-field s z x a.1) (W (a.1+v.1)-W a.1)
  have hsub : cut N ⊆ cut L := fun _ h => mem_cut.mpr ((mem_cut.mp h).trans (by gcongr))
  have hd (a) (ha : a ∈ Gap.box (3*L)) : field s z d a = W a :=
    chart_put s e T hT hi hf (restrict _ W) ⟨a,ha⟩
  have hsum (a : Square (2*L)) (k : Fin 6) : f (flagAt s z a.1 k) = ∑ v ∈ cut N, g a v := by
    rw [← sum_spin N k.val (g a)]
    refine sum_congr rfl fun v hv => ?_
    rw [turned_step s hs hq hR hz x k a.2 (hsub hv),
      turned_step s hs hq hR hz d k a.2 (hsub hv),work_turn _ _ _ hχ hk hk' hb hl,
      hd _ (outer_box a.2 (Gap.box_cut (spin_mem (hsub hv) k))),
      hd _ (mono_box (by omega) a.2)]
  have heq : (∑ t : Square (2*L) × Fin 6, ∑ v ∈ cut N, g t.1 v) = ∑ r, f r := by
    refine Fintype.sum_of_injective _ (flags_inj s hs hq hR hz) _ _ ?_
      (fun t => (hsum t.1 t.2).symm)
    intro r hr
    refine sum_eq_zero fun v hv => ?_
    have ho : Intrinsic.step s d r v.1 = 0 :=
      outside_match s hs hq hR hz e T he hT ht E hi hw hr (hsub hv)
    rw [ho,work_zero]
  change 1/12 * (∑ r, f r) = 1/2 * (∑ a, ∑ v ∈ cut N, g a v)
  rw [← heq,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum]
  ring

end LJ.Exp.Atlas.Pressure
