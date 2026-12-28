import LJExp.Faces.EmptyCircle

/-!
# Multiplicity of the open faces

Differences of powers with respect to two circles are affine. Evaluating
the difference at a common interior point from each side traps it at
zero. Strict emptiness and positive barycentric weights then identify
the vertices, including their particle labels.
-/

open Function Set
open scoped Classical

noncomputable section
namespace LJ.Exp.Faces

open Labels (Fan Flag)

variable {ι : Type} {x : ι → Plane} {i j k i' j' k' : ι} {p : Plane} {ℓ q : ℝ}

namespace Circle

def power (C : Circle x i j k) (z : Plane) : ℝ := ‖z-C.o‖^2 - C.r^2

lemma zero (C : Circle x i j k) :
    C.power (x i) = 0 ∧ C.power (x j) = 0 ∧ C.power (x k) = 0 := by
  simp [power,C.left,C.mid,C.right]

lemma pos (C : Circle x i j k) (m : ι) (hi : m ≠ i) (hj : m ≠ j) (hk : m ≠ k) :
    0 < C.power (x m) := by
  have hr : 0 ≤ C.r := C.left ▸ norm_nonneg _
  exact sub_pos.mpr (pow_lt_pow_left₀ (C.outside m hi hj hk) hr two_ne_zero)

lemma nonneg (C : Circle x i j k) (m : ι) : 0 ≤ C.power (x m) := by
  by_cases h : m = i
  · rw [h,C.zero.1]
  by_cases h' : m = j
  · rw [h',C.zero.2.1]
  by_cases h'' : m = k
  · rw [h'',C.zero.2.2]
  exact (C.pos m h h' h'').le

private lemma interpolate (C : Circle x i j k) (D : Circle x i' j' k')
    (s t : ℝ) (a b c : Plane) :
    let z := a + (s • (b-a) + t • (c-a))
    D.power z - C.power z = (1-s-t) * (D.power a - C.power a) +
      s * (D.power b - C.power b) + t * (D.power c - C.power c) := by
  simp only [power, norm_sub_sq_real, inner_add_left, inner_sub_left, real_inner_smul_left]
  ring

lemma interior_le (C : Circle x i j k) (D : Circle x i' j' k')
    (h : p ∈ inside (x i) (x j) (x k)) : C.power p ≤ D.power p := by
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := h
  apply sub_nonneg.mp
  rw [interpolate, C.zero.1, C.zero.2.1, C.zero.2.2, sub_zero, sub_zero, sub_zero]
  exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (D.nonneg i))
    (mul_nonneg hs.le (D.nonneg j))) (mul_nonneg ht.le (D.nonneg k))

lemma incident (C : Circle x i j k) (D : Circle x i' j' k')
    (h : p ∈ inside (x i) (x j) (x k)) (h' : p ∈ inside (x i') (x j') (x k')) :
    (i = i' ∨ i = j' ∨ i = k') ∧ (j = i' ∨ j = j' ∨ j = k') ∧ (k = i' ∨ k = j' ∨ k = k') := by
  have he := sub_eq_zero.mpr ((D.interior_le C h').antisymm (C.interior_le D h))
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := h
  rw [interpolate, C.zero.1, C.zero.2.1, C.zero.2.2, sub_zero, sub_zero, sub_zero] at he
  have hst' : 0 < 1-s-t := by linarith
  have hi := mul_nonneg hst'.le (D.nonneg i)
  have hj := mul_nonneg hs.le (D.nonneg j)
  have hk := mul_nonneg ht.le (D.nonneg k)
  refine ⟨?_,?_,?_⟩
  · by_contra! hf
    linarith only [he,hj,hk,mul_pos hst' (D.pos i hf.1 hf.2.1 hf.2.2)]
  · by_contra! hf
    linarith only [he,hi,hk,mul_pos hs (D.pos j hf.1 hf.2.1 hf.2.2)]
  · by_contra! hf
    linarith only [he,hi,hj,mul_pos ht (D.pos k hf.1 hf.2.1 hf.2.2)]

end Circle

/-- The ordered rim `k → k+1` fixes one triangle at the central label. -/
def face (x : ι → Plane) (ν : Fan ι) (z : Flag ι) :=
  inside (x z.1) (x (ν z.1 z.2)) (x (ν z.1 (z.2+1)))

def weight (x : ι → Plane) (ν : Fan ι) (z : Flag ι) :=
  area (x z.1) (x (ν z.1 z.2)) (x (ν z.1 (z.2+1)))

def FansOn (ℓ q : ℝ) (x : ι → Plane) (F : Finset ι) (ν : Fan ι) : Prop :=
  ∀ i ∈ F, Local.HexAt q (Gen.resc ℓ x) i (ν i)

variable {F : Finset ι} {ν : Fan ι}

lemma unique_corner (ha : 0 < ℓ) (hq : q ≤ 1/50)
    (h : Local.HexAt q (Gen.resc ℓ x) i (ν i)) {b d : Fin 6}
    (hb : p ∈ face x ν (i,b)) (hd : p ∈ face x ν (i,d)) : b = d := by
  obtain ⟨C⟩ := empty_circle ha hq h b
  obtain ⟨D⟩ := empty_circle ha hq h d
  obtain ⟨-,h1,h2⟩ := C.incident D hb hd
  have hin := (Labels.relax h hq).injective'
  have h3 := (h1.resolve_left (h.ne _)).imp (fun e => hin e) (fun e => hin e)
  have h4 := (h2.resolve_left (h.ne _)).imp (fun e => hin e) (fun e => hin e)
  exact (by decide : ∀ b d : Fin 6, b = d ∨ b = d+1 → b+1 = d ∨ b+1 = d+1 → b = d)
    b d h3 h4

/-- At any point the centres of all covering open faces belong to one
triple. Each centre occurs at most once. -/
theorem multiplicity (ha : 0 < ℓ) (hq : q ≤ 1/50) (h : FansOn ℓ q x F ν) (p : Plane) :
    ((F ×ˢ Finset.univ).filter fun z => p ∈ face x ν z).card ≤ 3 := by
  let T := (F ×ˢ Finset.univ).filter fun z => p ∈ face x ν z
  have ht (z : Flag ι) (hz : z ∈ T) : z.1 ∈ F ∧ p ∈ face x ν z :=
    ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1,(Finset.mem_filter.mp hz).2⟩
  rcases T.eq_empty_or_nonempty with he|⟨⟨i,b⟩,hb⟩
  · change T.card ≤ 3
    simp [he]
  let B : Finset ι := {i,ν i b,ν i (b+1)}
  have hc : B.card ≤ 3 := by
    unfold B
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) 1)
  obtain ⟨D⟩ := empty_circle ha hq (h i (ht _ hb).1) b
  refine le_trans (Finset.card_le_card_of_injOn (s := T) Prod.fst ?_ ?_) hc
  · rintro ⟨j,d⟩ hj
    obtain ⟨C⟩ := empty_circle ha hq (h j (ht _ hj).1) d
    have hm := (C.incident D (ht _ hj).2 (ht _ hb).2).1
    simpa [B] using hm
  · rintro ⟨j,d⟩ hj ⟨j',d'⟩ hj' (he : j = j')
    subst j'
    exact Prod.ext rfl (unique_corner ha hq (h j (ht _ hj).1) (ht _ hj).2 (ht _ hj').2)

end LJ.Exp.Faces
