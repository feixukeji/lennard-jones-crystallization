import LJExp.Deformation.Region
import LJExp.Pinned.Price

/-! # Embedding a displaced finite lattice piece in a torus

Extend the displacement by zero at holes. Only occupied pairs enter the
energy and the Lipschitz test. The reindexing below also applies to the
nearest-neighbour strain.
-/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation
open LJ Vibration Pinned

def gradCost {N : ℕ} (z : Fin N → Low.Site) (p : Fin N → Plane) :=
  ∑ i, ∑ j, if ‖triPoint 1 (z i-z j)‖ = 1 then ‖p i - p j‖^2 else (0:ℝ)

namespace Piece
variable {I : Type} {M N : ℕ} [NeZero M] {z : Fin N → Low.Site}

def lift (M : ℕ) (z : Fin N → Low.Site) (p : Fin N → Plane) : Tor M → Plane :=
  Function.extend (addr M z) p 0

omit [NeZero M] in
lemma lift_addr (ha : Function.Injective (addr M z)) (p : Fin N → Plane) (i : Fin N) :
    lift M z p (addr M z i) = p i := ha.extend_apply p 0 i

omit [NeZero M] in
lemma lift_hole (p : Fin N → Plane) {i : Tor M} (hi : ¬ occupied M z i) :
    lift M z p i = 0 := Function.extend_apply' (f := addr M z) p 0 i hi

private lemma zero_offset (p : Low.Site) (he : offset M p = 0)
    (hp : ‖triPoint 1 p‖ < M) : p = 0 := by
  have h (a : ℤ) (ha : (a : ZMod M) = 0) : (M : ℤ) ∣ a := by
    have h₁ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff 0 a M).mp (by simp [ha]))
    simpa using h₁
  obtain ⟨a,ha⟩ := h p.1 (congrArg Prod.fst he)
  obtain ⟨b,hb⟩ := h p.2 (congrArg Prod.snd he)
  have e : triPoint 1 p = triPoint (M:ℝ) (a,b) := by
    ext i; fin_cases i <;> simp [triPoint,ha,hb] <;> ring
  rw [e] at hp
  have hz : ((a,b) : Low.Site) = 0 := by
    by_contra h'
    exact hp.not_ge (Low.norm_triPoint_pos (by exact_mod_cast NeZero.pos M) h')
  have ha' : a = 0 := congrArg Prod.fst hz
  have hb' : b = 0 := congrArg Prod.snd hz
  exact Prod.ext (by simp [ha,ha']) (by simp [hb,hb'])

lemma direction (hfit : fits M z) (i j : Fin N) (v : NZ) (hv : v ∈ cut M)
    (h : addr M z i + offset M v.1 = addr M z j) : z j - z i = v.1 := by
  have hM : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have he := add_left_cancel ((addr_sub M z i j).trans h.symm)
  have hv' : ‖triPoint 1 v.1‖ ≤ (M:ℝ)/4 := mem_cut.mp hv
  apply sub_eq_zero.mp
  refine zero_offset (M := M) _ ?_ ?_
  · rw [show offset M (z j-z i-v.1) = offset M (z j-z i) - offset M v.1 by
       ext <;> simp [offset],he,sub_self]
  · rw [Low.triPoint_sub']
    exact (norm_sub_le _ _).trans_lt (by linarith [hfit i j])

lemma lift_small {δ : ℝ} (hz : Function.Injective z) (hfit : fits M z) (e : I ↪ Fin N)
    {p : Fin N → Plane} (hp : ∀ i j, ‖p i-p j‖ ≤ δ * ‖triPoint 1 (z i-z j)‖) :
    smallOn (active M z e) (occupied M z) (lift M z p) δ := by
  rintro v hv _ ⟨i,rfl⟩ ⟨j,hj⟩ -
  have h := direction hfit i j v hv hj.symm
  have ha := addr_inj hz hfit
  rw [diff, ← hj, lift_addr ha, lift_addr ha, Vibration.rad, ← h]
  exact hp j i

lemma reindex (hz : Function.Injective z) (hfit : fits M z)
    (F : Low.Site → Tor M → Tor M → ℝ) :
    (∑ i, ∑ v ∈ cut M, if occupied M z i ∧ occupied M z (i + offset M v.1) then
      F v.1 i (i + offset M v.1) else 0) =
      ∑ i, ∑ j ∈ univ.erase i, F (z j - z i) (addr M z i) (addr M z j) := by
  symm
  refine Fintype.sum_of_injective _ (addr_inj hz hfit) _ _ ?_ ?_
  · intro i hi
    have hi' : ¬occupied M z i := hi
    simp [hi']
  intro i
  have hi : occupied M z (addr M z i) := Set.mem_range_self i
  simp only [hi,true_and,← sum_filter]
  have hj (j) (h : j ∈ univ.erase i) : z j - z i ≠ 0 :=
    sub_ne_zero.mpr (hz.ne (mem_erase.mp h).1)
  let f := fun j h => (⟨z j-z i,hj j h⟩ : NZ)
  refine sum_bij f ?_ ?_ ?_ ?_
  · intro j h
    exact mem_filter.mpr ⟨mem_cut.mpr (hfit i j), ⟨j,(addr_sub M z i j).symm⟩⟩
  · intro j h k h' he
    exact hz (sub_left_inj.mp (congrArg Subtype.val he))
  · intro v hv
    obtain ⟨hv',j,hj'⟩ := mem_filter.mp hv
    have he := direction hfit i j v hv' hj'.symm
    have hji : j ≠ i := by rintro rfl; exact v.2 (by rw [← he,sub_self])
    exact ⟨j,mem_erase.mpr ⟨hji,mem_univ _⟩,Subtype.ext he⟩
  · intro j _
    simp only [f,addr_sub]

lemma shifted_integral [Fintype I] {m n κ β ℓ : ℝ} {χ : ℝ → ℝ}
    (hz : Function.Injective z) (hfit : fits M z) (e : I ↪ Fin N)
    (T : (I → Plane) →L[ℝ] (Fin N → Plane)) (hT : ∀ x i, T x (e i) = x i)
    (h₀ : ∀ x j, j ∉ Set.range e → T x j = 0)
    {Y p : Fin N → Plane} (U : Plane ≃ₗᵢ[ℝ] Plane)
    (hy : ∀ i j, Y i - Y j = U (triPoint ℓ (z i-z j) + (p i-p j)))
    (L : Field (active M z e) →L[ℝ] ℝ) :
    let P := active M z e
    let B := L.comp (pull (freeEquiv e (addr_inj hz hfit)) U)
    (∫⁻ v, ee (-(Comparison.vibrationEnergy m n χ κ β Y (T v) + B v))) =
    ∫⁻ x, ee (-(shiftedEnergy m n χ κ β ℓ P (occupied M z) (lift M z p) x + L x)) := by
  intro P B
  have ha := addr_inj hz hfit
  let a := freeEquiv e ha
  rw [← pull_integral a U]
  refine lintegral_congr fun v => ?_
  let x := pull a U v
  have hx (j : Fin N) : T v j = U (Pinned.extend P x (addr M z j)) := by
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      rw [hT,extend_in P x _ (show P (addr M z (e i)) from ⟨i,rfl⟩)]
      change v i = U (U.symm (v (a.symm (a i))))
      rw [a.symm_apply_apply,U.apply_symm_apply]
    · have he : ¬P (addr M z j) := by
        rintro ⟨i,hi⟩
        exact hj ⟨i,ha hi⟩
      rw [h₀ v j hj, extend_out P x _ he, map_zero]
  have he : shiftedEnergy m n χ κ β ℓ P (occupied M z) (lift M z p) x =
      Comparison.vibrationEnergy m n χ κ β Y (T v) := by
    let F := fun b i j => Wz m n χ κ β (triPoint ℓ b + (lift M z p j - lift M z p i))
      (Pinned.extend P x j - Pinned.extend P x i)
    rw [energy_pairs]
    exact congrArg ((1/2:ℝ) * ·) ((reindex hz hfit F).trans (by
      simp only [F, lift_addr ha, hy, hx, ← map_sub, frame]))
  rw [← he]
  rfl

end Piece
end LJ.Exp.Deformation
