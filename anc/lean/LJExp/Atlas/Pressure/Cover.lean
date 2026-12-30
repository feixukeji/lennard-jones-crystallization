import LJExp.Atlas.Pressure.SingleTrace

/-! # Counting the flags lost when the comparison scale doubles -/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation
open LJ.Low (Site)
open Labels (Stars Flag)

variable {I J : Type} [Fintype I] [Fintype J] {K : I → Prop} {y : I → Plane}
  {q R : ℝ} {d M : ℕ} {z : Flag I}

def active (K : I → Prop) (y : I → Plane) (d : ℕ) :=
  univ.filter fun z : Flag I => ¬K z.1 ∧ (d = 1 ∨ deep K y z.1 (10000*d))

lemma active_iff : z ∈ active K y d ↔ ¬K z.1 ∧ (d = 1 ∨ deep K y z.1 (10000*d)) := by
  simp only [active,mem_filter,mem_univ,true_and]

def pins (K : I → Prop) := univ.filter K

lemma pins_card (e : J ↪ I) (he : ∀ i, K i ↔ i ∉ Set.range e) :
    ((pins K).card:ℝ) = Fintype.card I - (Fintype.card J:ℝ) := by
  have he' : pins K = univ \ univ.image e := by ext i; simp [pins,he,Set.mem_range]
  rw [he',card_sdiff_of_subset (subset_univ _),card_image_of_injective _ e.injective,
    card_univ,card_univ,Nat.cast_sub (Fintype.card_le_of_injective e e.injective)]

def coverCost := (6:ℝ) * 120001^2
lemma coverCost_pos : 0 < coverCost := by unfold coverCost; positivity

lemma near_count (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hd : 1 ≤ d)
    (S : Finset (Flag I)) (h : ∀ z ∈ S, ¬deep K y z.1 (30000*d)) :
    (S.card:ℝ) ≤ coverCost * (pins K).card * (d:ℝ)^2 := by
  let U := fun j => univ.filter fun i => ‖y i-y j‖ ≤ 30000*d*aLJ
  have hu (j) : ((U j).card:ℝ) ≤ 120001^2 * (d:ℝ)^2 := by
    have ha := aLJ_pos
    refine (Local.card_le_disc (half_pos ha) (by positivity) (U j) y
      (fun i _ k _ hi => hs i k hi) (y j)
      (fun _ hi => (mem_filter.mp hi).2)).trans ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [show 2*(30000*(d:ℝ)*aLJ)/(aLJ/2) = 120000*d by field_simp; ring]
    linarith [show 1 ≤ (d:ℝ) by exact_mod_cast hd]
  have hsub : S ⊆ (pins K).biUnion (fun j => U j ×ˢ univ) := by
    intro z hz
    have h' := h z hz
    unfold deep at h'
    push Not at h'
    obtain ⟨j,hj,hk⟩ := h'
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hk⟩,mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,by rw [norm_sub_rev]; exact hj⟩,mem_univ _⟩⟩
  have h₀ := (card_le_card hsub).trans (card_biUnion_le)
  refine (Nat.cast_le.mpr h₀).trans ?_
  rw [Nat.cast_sum]
  refine le_trans (sum_le_sum (g := fun _ => 120001^2 * (d:ℝ)^2 * 6) fun i _ => ?_) ?_
  · simp only [card_product,card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (hu i) (by norm_num : (0:ℝ) ≤ 6)
  rw [sum_const,nsmul_eq_mul]; unfold coverCost; exact le_of_eq (by ring)

omit [Fintype I] in
lemma corner_box (d : ℕ) (k : Corners) : corner 0 d k ∈ Gap.box d := by
  obtain ⟨k,j⟩ := k
  fin_cases k <;> fin_cases j <;> simp [Gap.mem_box,corner]

variable (s : Stars (Gap.far K y R) q y)

def translate (s : Stars (Gap.far K y R) q y) (d : ℕ) (k : Corners) :=
  Gap.move s (corner 0 d k)

omit [Fintype I] in
lemma translate_dist (d : ℕ) (k : Corners) (z : Flag I) :
    ‖y (translate s d k z).1-y z.1‖ ≤ 4*d*aLJ := by
  have h := Gap.walk_dist s (Gap.path (corner 0 d k)) z
  have hh : ((Gap.path (corner 0 d k)).length:ℝ) ≤ 2*d :=
    by exact_mod_cast Gap.box_path (corner_box d k)
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) aLJ_pos.le)

lemma shift_active (hd : 1 ≤ d) (k : Corners) {z : Flag I}
    (h : z ∈ active K y (2*d)) : translate s d k z ∈ active K y d := by
  have h₁ := (active_iff.mp h).2.resolve_left (by omega)
  have h₂ : deep K y (translate s d k z).1 (10000*d) := by
    apply h₁.step
    push_cast
    linarith only [translate_dist s d k z,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) aLJ_pos.le]
  exact active_iff.mpr ⟨h₂.center (by positivity),Or.inr h₂⟩

lemma shift_near (k : Corners) {z : Flag I}
    (h : z ∉ (active K y (2*d)).image (translate s d k)) : ¬deep K y z.1 (30000*d) := by
  intro hz
  let w := (translate s d k).symm z
  have hw : translate s d k w = z := Equiv.apply_symm_apply _ _
  have h₁ := translate_dist s d k w
  rw [hw,norm_sub_rev] at h₁
  have h₂ : deep K y w.1 (10000*((2*d:ℕ):ℝ)) := by
    apply hz.step
    push_cast
    linarith only [h₁,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) aLJ_pos.le]
  exact h (mem_image.mpr ⟨w,active_iff.mpr ⟨h₂.center (by positivity),Or.inr h₂⟩,hw⟩)

omit [Fintype I] in
lemma deep_size (hy : ∀ i j, ‖y i-y j‖ ≤ M*aLJ) (hk : ∃ i, K i)
    (h : deep K y z.1 (10000*d)) : 10000*d < M := by
  obtain ⟨j,hj⟩ := hk
  by_contra! he
  have he' : (M:ℝ) ≤ 10000*d := by exact_mod_cast he
  exact h j ((hy _ _).trans (mul_le_mul_of_nonneg_right he' aLJ_pos.le)) hj

end LJ.Exp.Atlas.Pressure
