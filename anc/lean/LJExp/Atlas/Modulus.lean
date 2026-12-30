import LJExp.Atlas.Joint

/-! # Point estimates for either metric on a pinned graph

Taking the modulus removes the holonomy and permits comparison with
the scalar Dirichlet form on the physical configuration.
-/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Gap Vibration
open Labels (Flag Stars Locked)
open LJ.Exp.Euclidean (Vec pack dim)

variable {I J : Type} [Fintype I] [Fintype J] {P K : I → Prop}
  {y u : I → Plane} {q R : ℝ} (s : Stars P q y)

def modulus (u : I → Plane) (i : I) := ‖u i‖ • (!₂[1,0] : Plane)

omit [Fintype I] in
lemma mod_norm (u : I → Plane) (i : I) : ‖modulus u i‖ = ‖u i‖ := by
  have e : ‖(!₂[1,0] : Plane)‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
    rw [Low.norm_two]; norm_num
  rw [modulus,norm_smul,norm_norm,e,mul_one]

omit [Fintype I] in
lemma mod_pair (z w : Flag I) (u : I → Plane) :
    ‖modulus u w.1-modulus u z.1‖ ≤ ‖Intrinsic.read u w-Intrinsic.read u z‖ := by
  have e : ‖(!₂[1,0] : Plane)‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
    rw [Low.norm_two]; norm_num
  rw [modulus,modulus,← sub_smul,norm_smul,Real.norm_eq_abs,e,mul_one,
    ← read_norm w,← read_norm z]
  exact abs_norm_sub_norm_le _ _

lemma mod_energy (hp : ∀ i, ¬K i → ¬P i) (hu : Locked K u) :
    shortSq y (modulus u) ≤ 2 * Intrinsic.gradient s u := by
  let h := fun i j => if K i then 0 else short y (modulus u) i j
  have comp (i j) : short y (modulus u) i j ≤ h i j+h j i := by
    have eq : short y (modulus u) j i = short y (modulus u) i j := by
      rw [short,short,norm_sub_rev (y i),norm_sub_rev (modulus u i)]
    simp only [h,eq]
    by_cases hi : K i
    · by_cases hj : K j
      · simp [hi,hj,short,modulus,hu i hi,hu j hj]
      simp [hi,hj]
    simp only [hi,ite_false]
    exact le_add_of_nonneg_right (by split; exact le_rfl; exact short_nn _ _ _ _)
  have row (i : I) : ∑ j, h i j ≤ ∑ k : Fin 6, ‖Intrinsic.step s u (i,k) (1,0)‖^2 := by
    by_cases hi : K i
    · simp only [h,ite_eq_left hi,sum_const_zero]
      exact sum_nonneg fun _ _ => sq_nonneg _
    let ν := Labels.nb s.f i
    have hg := s.fits i (.inl (hp _ hi))
    have h₁ : ∑ j, h i j ≤ ∑ j ∈ univ.image ν, h i j := by
      refine le_of_eq (sum_subset (subset_univ _) ?_).symm
      intro j _ hj
      simp only [h,hi,ite_false,short]
      split
      · rename_i hdist
        by_cases hj' : j = i
        · simp [hj']
        obtain ⟨k,hk⟩ := hg.cover j hj' hdist
        exact False.elim (hj (mem_image.mpr ⟨k,mem_univ _,hk⟩))
      rfl
    rw [sum_image (Labels.relax hg s.small).injective'.injOn] at h₁
    refine h₁.trans (sum_le_sum fun k _ => ?_)
    simp only [h,hi,ite_false,short]
    split
    · have h₀ := mod_pair (i,k) (move s (Local.eu 0) (i,k)) u
      have e : (move s (Local.eu 0) (i,k)).1 = ν k := by
        rw [move_unit]; exact (dest_nb s (i,k) 0).trans (by rw [add_zero])
      rw [e] at h₀
      exact pow_le_pow_left₀ (norm_nonneg _) h₀ _
    exact sq_nonneg _
  have h₁ := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => comp i j
  simp only [sum_add_distrib] at h₁
  rw [sum_comm (f := fun i j => h j i)] at h₁
  rw [Intrinsic.gradient,Fintype.sum_prod_type,two_mul]
  exact h₁.trans (add_le_add (sum_le_sum fun i _ => row i) (sum_le_sum fun i _ => row i))

lemma point_of_pin (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hb : Buffered K y)
    (hu : Locked K u) (hpin : ∃ i, K i) (hr : ∀ i j, length y i j ≤ R) (j : I) :
    ‖u j‖^2 ≤ logScale R * shortSq y u := by
  obtain ⟨i,hi⟩ := hpin
  have h := pair_resistance hs hb hu i j
  rw [hu _ hi,sub_zero] at h
  have h₁ : 0 ≤ length y i j := div_nonneg (norm_nonneg _) aLJ_pos.le
  have := overlap_nonneg
  have := shortSq_nn y u
  refine h.trans ?_
  unfold logScale
  gcongr
  exact hr _ _

lemma intrinsic_point (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hb : Buffered K y)
    (hp : ∀ i, ¬K i → ¬P i) (hu : Locked K u) (hpin : ∃ i, K i)
    (hr : ∀ i j, length y i j ≤ R) (j : I) :
    ‖u j‖^2 ≤ 2*logScale R * Intrinsic.gradient s u := by
  have h : Locked K (modulus u) := fun i hi => by simp [modulus,hu _ hi]
  have hR : 0 ≤ R := (div_nonneg (norm_nonneg _) aLJ_pos.le).trans (hr j j)
  rw [← mod_norm]
  exact (point_of_pin hs hb h hpin hr j).trans ((mul_le_mul_of_nonneg_left
    (mod_energy s hp hu) (logScale_pos hR).le).trans_eq (by ring))

lemma physical_point (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hb : Buffered K y)
    (hu : Locked K u) (hpin : ∃ i, K i) (hr : ∀ i j, length y i j ≤ R) (j : I) :
    ‖u j‖^2 ≤ logScale R * shortSq y (physical s u) := by
  have h := point_of_pin hs hb (locked_physical s hu) hpin hr j
  rwa [physical,LinearIsometryEquiv.norm_map] at h

lemma metric_basis (T : Vec (dim J) →L[ℝ] (I → Plane))
    (ht : Function.Injective T)
    (h : ∀ x i, ‖T x i‖^2 ≤ R * physicalMetric s T x) :
    ∃ (d : ℕ) (E : Vec (dim J) ≃ₗ[ℝ] Vec d), ∀ x, ‖E x‖^2 = physicalMetric s T x := by
  let a := fun i : I => (ContinuousLinearMap.proj i : (I → Plane) →L[ℝ] Plane).comp
    ((place s).comp T)
  let g := fun p : I × I => if ‖y p.2-y p.1‖ ≤ 13/10*aLJ then a p.2-a p.1 else 0
  have eq (x) : (∑ p, ‖g p x‖^2) = physicalMetric s T x := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      change ‖(if ‖y j-y i‖ ≤ 13/10*aLJ then a j-a i else 0) x‖^2 = _
      rw [short]
      split
      · rfl
      simp
  have hin (x) (hx : ∀ p, g p x = 0) : x = 0 := by
    apply ht
    rw [map_zero]
    funext i
    have he := h x i
    rw [← eq] at he
    simp only [hx,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      sum_const_zero,mul_zero] at he
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (T x i)])
  obtain ⟨d,E,hE⟩ := Euclidean.basis_for g hin
  exact ⟨d,E,fun x => (hE x).trans (eq x)⟩

end LJ.Exp.Atlas
