import LJExp.Finite.Exact.Window
import LJExp.Finite.Exterior

/-!
# Displacements of a finite lattice piece

Use an auxiliary torus with period larger than the diameter. On the plane
the resulting displacements are small relative to *every* omitted lattice
site. The cost of the auxiliary torus boundary depends only on two exit counts.
-/

open MeasureTheory hiding extend
open Set Filter
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Vibration Pinned Transport
open LJ.Low (Site)

variable {M N j : ℕ} [NeZero M] {S : Finset Site} {z : Fin N → Site}
  {κ β ℓ : ℝ} {short : Bool}

def edges (S : Finset Site) : ℝ := Gen.exits S (1,0) + (Gen.exits S (0,1) : ℝ)

def present (M : ℕ) (z : Fin N → Site) (i : Tor M) : Prop := occupied M z i

lemma edges_nonneg (S : Finset Site) : 0 ≤ edges S := by unfold edges; positivity

lemma edges_pos (hs : S.Nonempty) : 1 ≤ edges S := by
  obtain ⟨p,hp,h⟩ := S.exists_min_image Prod.fst hs
  have h₁ : p-(1,0) ∉ S := by
    intro hx
    have := h _ hx
    simp at this
  have h₂ : 1 ≤ Gen.exits S (1,0) :=
    Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,h₁⟩⟩
  exact le_add_of_le_of_nonneg (by exact_mod_cast h₂) (Nat.cast_nonneg _)

private lemma binary_sum (P : Tor M → Prop) [DecidablePred P] (v : Site) :
    ∑ i, ‖diff (flag P) v i‖ ^ 2 =
      2 * ∑ i, (if P i ∧ ¬P (i + offset M v) then (1:ℝ) else 0) := by
  let f := fun i => if P i then (1:ℝ) else 0
  have h₀ (i : Tor M) : ‖diff (flag P) v i‖ ^ 2 =
      2 * (if P i ∧ ¬P (i + offset M v) then (1:ℝ) else 0) + f (i + offset M v) - f i := by
    rw [diff,← jump_eq]
    by_cases hi : P i <;> by_cases hj : P (i+offset M v) <;> norm_num [jump,f,hi,hj]
  simp only [h₀,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    show ∑ i, f (i+offset M v) = ∑ i, f i from Equiv.sum_comp (Equiv.addRight _) f,
    add_sub_cancel_right]

private lemma direction (e : Fin N ≃ S) (hz : z = Subtype.val ∘ e)
    (hi : Function.Injective (addr M z)) (v : Site) :
    ∑ i, ‖diff (flag (present M z)) v i‖ ^ 2 ≤ 2 * (Gen.exits S v : ℝ) := by
  let P := present M z
  let f := fun i => if P i ∧ ¬P (i + offset M v) then (1:ℝ) else 0
  let g := fun p : Site => if p+v ∉ S then (1:ℝ) else 0
  have h₁ : ∑ i, f (addr M z i) = ∑ i, f i :=
    Fintype.sum_of_injective _ hi _ f (fun i h => ite_eq_right fun he => h he.1) (fun _ => rfl)
  have h₂ : ∑ i, g (z i) = (Gen.exits S v:ℝ) := by
    simp only [hz,Function.comp_apply]
    rw [e.sum_comp (fun p : S => g p.1),Finset.sum_coe_sort S g,← Gen.exits_neg,Gen.exits]
    simp only [g, sub_neg_eq_add, Finset.sum_boole]
  rw [binary_sum,← h₂]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  change ∑ i, f i ≤ _
  rw [← h₁]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : z i + v ∈ S
  · have he : P (addr M z i+offset M v) := by
      refine ⟨e.symm ⟨_,h⟩,?_⟩
      have h₃ : z (e.symm ⟨_,h⟩) = z i+v :=
        (congrFun hz _).trans (congrArg Subtype.val (e.apply_symm_apply ⟨_,h⟩))
      rw [addr,h₃]; ext <;> simp [addr,offset]
    simp [f,he,g,h]
  simp only [g,ite_eq_left h,f]
  split <;> norm_num

lemma boundary_edges (e : Fin N ≃ S) (hz : z = Subtype.val ∘ e)
    (hi : Function.Injective (addr M z)) : boundary (present M z) ≤ 2 * edges S := by
  unfold boundary gradSq edges
  rw [mul_add]
  exact add_le_add (direction e hz hi _) (direction e hz hi _)

def inside (j : ℕ) (z : Fin N → Site) : Prop :=
  ∀ i k, ‖triPoint 1 (z i - z k)‖ ≤ (j:ℝ)+1

lemma inside.fits (h : inside j z) : Pinned.fits (period j) z := by
  intro i k
  unfold period; push_cast; linarith [h k i, Nat.cast_nonneg (α := ℝ) j]

private lemma offset_eq {p q : Site} (he : offset M p = offset M q)
    (hd : ‖triPoint 1 p - triPoint 1 q‖ < M) : p = q := by
  have h (a : ℤ) (ha : (a : ZMod M) = 0) : (M : ℤ) ∣ a := by
    have h₁ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff 0 a M).mp (by simp [ha]))
    simpa using h₁
  have hz : offset M (p-q) = 0 := by
    rw [show offset M (p-q) = offset M p - offset M q by ext <;> simp [offset],he,sub_self]
  rw [← Low.triPoint_sub'] at hd
  obtain ⟨a,ha⟩ := h (p-q).1 (congrArg Prod.fst hz)
  obtain ⟨b,hb⟩ := h (p-q).2 (congrArg Prod.snd hz)
  have e : triPoint 1 (p-q) = triPoint (M:ℝ) (a,b) := by
    ext i; fin_cases i <;> simp only [triPoint,ha,hb] <;> simp <;> ring
  rw [e] at hd
  have h₀ : ((a,b) : Site) = 0 := by
    by_contra h'
    exact hd.not_ge (Low.norm_triPoint_pos (by exact_mod_cast NeZero.pos M) h')
  have ha' : a = 0 := congrArg Prod.fst h₀
  have hb' : b = 0 := congrArg Prod.snd h₀
  exact sub_eq_zero.mp (Prod.ext (by rw [ha,ha']; simp) (by rw [hb,hb']; simp))

private lemma near_missing (h : inside j z) (i : Fin N) (q : Site)
    (hq : q ∉ range z) (hd : ‖triPoint 1 (q-z i)‖ ≤ 2*((j:ℝ)+1)) :
    ¬occupied (period j) z (offset (period j) q) := by
  rintro ⟨k,hk⟩
  apply hq
  refine ⟨k,offset_eq hk ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (triPoint 1 (z i)) _).trans_lt ?_
  rw [norm_sub_rev _ (triPoint 1 q),← Low.triPoint_sub',← Low.triPoint_sub']
  unfold period; push_cast; linarith [h k i, Nat.cast_nonneg (α := ℝ) j]

lemma witness (h : inside j z) (i : Fin N) :
    ∃ q, ¬occupied (period j) z (offset (period j) q) ∧
      ‖triPoint 1 (q-z i)‖ = 2*((j:ℝ)+1) := by
  let q := z i + (2*((j:ℤ)+1),0)
  have he : ‖triPoint 1 (q-z i)‖ = 2*((j:ℝ)+1) := by
    apply (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
    rw [norm_triPoint_sq,hexNat_cast]
    simp [q]
  have hq : q ∉ range z := by
    rintro ⟨k,hk⟩
    rw [← hk] at he
    linarith [h k i, Nat.cast_nonneg (α := ℝ) j]
  exact ⟨q,near_missing h i q hq he.le,he⟩

/-- Physical displacements. `short` adds a small-disc constraint for
arbitrary frozen containers. The other two conditions hold at both scales. -/
def moves (short : Bool) (κ ℓ : ℝ) (z : Fin N → Site) : Set (Fin N → Plane) :=
  {v | (∀ i k, ‖v i - v k‖ ≤ κ * ‖triPoint ℓ (z i - z k)‖) ∧
       (∀ i, ∀ q : Site, q ∉ range z → ‖v i‖ ≤ κ * ‖triPoint ℓ (q - z i)‖) ∧
       (short = true → ∀ i, ‖v i‖ ≤ κ * ℓ / 4)}

lemma moves_measurable (short : Bool) (κ ℓ : ℝ) (z : Fin N → Site) :
    MeasurableSet (moves short κ ℓ z) := by
  simp only [moves,ofPred_and,ofPred_forall]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
    measurableSet_le ((measurable_pi_apply i).sub (measurable_pi_apply k)).norm measurable_const).inter
    ((MeasurableSet.iInter fun i => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply i).norm measurable_const).inter
    (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun i =>
      measurableSet_le (measurable_pi_apply i).norm measurable_const))

lemma window_moves (h : inside j z) (hk : 0 < κ) (hb : 0 < β) (hl : 0 < ℓ)
    {x : Pinned.Field (present (period j) z)}
    (hx : x ∈ window (present (period j) z) short (κ*√β*ℓ/8)) :
    (√β)⁻¹ • (extend (present (period j) z) x ∘ addr (period j) z) ∈ moves short κ ℓ z := by
  let M := period j
  let P := present M z
  let u := extend P x
  have hp := Real.sqrt_pos.mpr hb
  have hg : u ∈ goodSet M (κ*√β*ℓ/2) := by
    rw [show κ*√β*ℓ/2 = 4*(κ*√β*ℓ/8) by ring]
    exact window_good _ (by positivity) hx
  have h₁ (i : Fin N) (q : Site) : ‖(√β)⁻¹ • u (offset M q) - (√β)⁻¹ • u (addr M z i)‖ ≤
      κ * ‖triPoint ℓ (q-z i)‖ := by
    have he : addr M z i + offset M (q-z i) = offset M q := by ext <;> simp [addr,offset]
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp,← he]
    refine (long_bond hg (by positivity) (addr M z i) (q-z i)).trans_eq ?_
    rw [Gen.triPoint_one_norm ℓ hl]; ring
  have h₂ (i : Fin N) (q : Site) (hq : ¬P (offset M q)) :
      ‖(√β)⁻¹ • u (addr M z i)‖ ≤ κ * ‖triPoint ℓ (q-z i)‖ := by
    have h₃ := h₁ i q
    rw [show u (offset M q) = 0 from extend_out _ _ _ hq,smul_zero,zero_sub,norm_neg] at h₃
    exact h₃
  refine ⟨fun i k => h₁ k (z i),?_,?_⟩
  · intro i q hq
    rcases le_total ‖triPoint 1 (q-z i)‖ (2*((j:ℝ)+1)) with hd | hd
    · exact h₂ i q (near_missing h i q hq hd)
    obtain ⟨p,hp',he⟩ := witness h i
    refine (h₂ i p hp').trans ?_
    rw [Gen.triPoint_one_norm ℓ hl,Gen.triPoint_one_norm ℓ hl,he]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hl.le) hk.le
  · rintro rfl i
    change ‖(√β)⁻¹ • u (addr M z i)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hp]
    exact (hx (addr M z i) true).trans_eq (by ring)

end LJ.Exp.Finite.Exact
