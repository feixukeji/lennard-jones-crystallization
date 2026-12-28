import LJExp.Pinned.Holes
import LJExp.Comparison.Center

/-! # Embedding a finite lattice piece in a larger torus

The labels may be any injective list of lattice sites. The entire piece
fits inside the interaction cutoff; no periodic image of a pair also fits.
Consequently the restricted torus sum with holes agrees exactly with
`Comparison.vibrationEnergy`, including its unordered-pair convention.
-/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Pinned
open LJ Vibration

variable {M N : ℕ} [NeZero M] {z : Fin N → Low.Site}

def fits (M : ℕ) (z : Fin N → Low.Site) :=
  ∀ i j, ‖triPoint 1 (z j - z i)‖ ≤ (M:ℝ)/4

def addr (M : ℕ) (z : Fin N → Low.Site) (i : Fin N) := offset M (z i)

def occupied (M : ℕ) (z : Fin N → Low.Site) := Set.range (addr M z)

omit [NeZero M] in
lemma addr_sub (M : ℕ) (z : Fin N → Low.Site) (i j) :
    addr M z i + offset M (z j - z i) = addr M z j := by
  ext <;> simp [addr,offset]

private lemma lattice_zero (p : Low.Site) (he : offset M p = 0)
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

lemma addr_inj (hz : Function.Injective z) (hfit : fits M z) :
    Function.Injective (addr M z) := by
  intro i j hij
  have hM : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  apply hz
  apply sub_eq_zero.mp
  refine lattice_zero (M := M) _ ?_ (by linarith [hfit j i])
  exact add_left_cancel (by rw [addr_sub,add_zero,hij] : addr M z j + offset M (z i-z j) =
    addr M z j + 0)

private lemma offset_unique (hfit : fits M z) (i j : Fin N) (v : NZ) (hv : v ∈ cut M)
    (h : addr M z i + offset M v.1 = addr M z j) : z j - z i = v.1 := by
  have hM : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have he := add_left_cancel ((addr_sub M z i j).trans h.symm)
  have hv' : ‖triPoint 1 v.1‖ ≤ (M:ℝ)/4 := mem_cut.mp hv
  apply sub_eq_zero.mp
  refine lattice_zero (M := M) _ ?_ ?_
  · rw [show offset M (z j-z i-v.1) = offset M (z j-z i) - offset M v.1 by
      ext <;> simp [offset],he,sub_self]
  · rw [Low.triPoint_sub']
    exact (norm_sub_le _ _).trans_lt (by linarith [hfit i j])

lemma reverse_bond (m n : ℝ) (χ : ℝ → ℝ) (κ β : ℝ) (z d : Plane) :
    Wz m n χ κ β (-z) (-d) = Wz m n χ κ β z d := by
  have e (s : ℝ) : ‖-z + s • -d‖ = ‖z + s • d‖ := by
    rw [smul_neg,← neg_add,norm_neg]
  simp only [Wz,Lz,e,norm_neg]

lemma energy_pairs (m n : ℝ) (χ : ℝ → ℝ) (κ β : ℝ) (Y u : Fin N → Plane) :
    Comparison.vibrationEnergy m n χ κ β Y u = 1/2 * ∑ i, ∑ j ∈ univ.erase i,
      Wz m n χ κ β (Y j-Y i) (u j-u i) := by
  let f := fun i j => Wz m n χ κ β (Y i-Y j) (u i-u j)
  have h (i j) : f i j = f j i := by
    unfold f
    rw [← neg_sub (Y j), ← neg_sub (u j), reverse_bond]
  rw [Gen.sum_erase_eq_two (fun i j => f j i) (fun i j => h j i)]
  rw [← mul_assoc,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => h i j

variable {P : Tor M → Prop} [DecidablePred P]

theorem cut_eq (hz : Function.Injective z) (hfit : fits M z)
    (hp : ∀ i, P i → occupied M z i)
    (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (x : Field P) :
    cutEnergy m n χ κ β ℓ P (holes P (occupied M z)) x =
      Comparison.vibrationEnergy m n χ κ β (triPoint ℓ ∘ z) (extend P x ∘ addr M z) := by
  rw [holes_eq P _ hp, energy_pairs]
  congr 1
  symm
  refine Fintype.sum_of_injective _ (addr_inj hz hfit) _ _ ?_ ?_
  · intro i hi
    have hi' : ¬occupied M z i := hi
    simp [hi']
  · intro i
    have hi : occupied M z (addr M z i) := Set.mem_range_self i
    simp only [hi,true_and,← sum_filter]
    let T := univ.erase i
    have hj (j) (h : j ∈ T) : z j - z i ≠ 0 :=
      sub_ne_zero.mpr (hz.ne (mem_erase.mp h).1)
    let f := fun j h => (⟨z j-z i,hj j h⟩ : NZ)
    refine sum_bij f ?_ ?_ ?_ ?_
    · intro j h
      exact mem_filter.mpr ⟨mem_cut.mpr (hfit i j), ⟨j,(addr_sub M z i j).symm⟩⟩
    · intro j h k h' e
      exact hz (sub_left_inj.mp (congrArg Subtype.val e))
    · intro v hv
      obtain ⟨hv',j,hj'⟩ := mem_filter.mp hv
      have he := offset_unique hfit i j v hv' hj'.symm
      have hji : j ≠ i := by rintro rfl; exact v.2 (by rw [← he,sub_self])
      exact ⟨j,mem_erase.mpr ⟨hji,mem_univ _⟩,Subtype.ext he⟩
    · intro j _
      simp only [Function.comp_apply,f,diff,addr_sub,Low.triPoint_sub']

end LJ.Exp.Pinned
