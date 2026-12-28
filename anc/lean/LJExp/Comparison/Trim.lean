import LJExp.Comparison.Removal

/-! # Deletion of the marked sites before integrating vibrations

The interactions among fixed sites cancel identically in the energy
difference. The choice of the deletion radius is uniform in the fine
test tolerance and independent of the number of sites.
-/

open Set
open scoped Classical
noncomputable section
namespace LJ.Exp.Comparison
open LJ LJ.Local LJ.Low LJ.LowStatement Labels

variable {ι : Type} [Fintype ι] {m n a ℓ R τ b t q ε C B : ℝ}
    {K : ι → Prop} {x y : ι → Plane} {w : Bits}

private lemma split_pairs (P K : ι → Prop) (h : ∀ i, ¬P i → K i)
    (f : ι → ι → ℝ) (hs : ∀ i j, f i j = f j i) (hz : ∀ i j, K i → K j → f i j = 0) :
    (∑ i, ∑ j, f i j) = (∑ i : Subtype P, ∑ j : Subtype P, f i j) +
      2 * ∑ j ∈ Finset.univ.filter (fun j => ¬P j),
        ∑ i ∈ Finset.univ.filter (fun i => ¬K i), f i j := by
  let Q := fun i => ¬ P i
  have he (j : Subtype Q) : ∑ i, f i j = ∑ i ∈ Finset.univ.filter (fun i => ¬ K i), f i j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ K]
    rw [Finset.sum_eq_zero (fun i hi => hz i j (Finset.mem_filter.mp hi).2 (h _ j.2)), zero_add]
  have hh (j : Subtype Q) :
      ∑ i : Subtype P, f i j = ∑ i ∈ Finset.univ.filter (fun i => ¬ K i), f i j := by
    have h₁ := he j
    rw [← Fintype.sum_subtype_add_sum_subtype P] at h₁
    rw [Finset.sum_eq_zero (s := Finset.univ (α := Subtype Q))
      (fun i _ => hz i j (h _ i.2) (h _ j.2)), add_zero] at h₁
    exact h₁
  have hodd : ∑ i : Subtype Q, ∑ j, f i j =
      ∑ i : Subtype Q, ∑ j ∈ Finset.univ.filter (fun j => ¬ K j), f j i := by
    exact Finset.sum_congr rfl fun i _ => by
      rw [← he i]; exact Finset.sum_congr rfl fun j _ => hs _ _
  have hv : (∑ i : Subtype P, ∑ j, f i j) =
      (∑ i : Subtype P, ∑ j : Subtype P, f i j) +
      ∑ j : Subtype Q, ∑ i ∈ Finset.univ.filter (fun i => ¬ K i), f i j := by
    simp_rw [← hh]
    rw [Finset.sum_comm (s := Finset.univ (α := Subtype Q)), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Fintype.sum_subtype_add_sum_subtype P _).symm
  rw [← Fintype.sum_subtype_add_sum_subtype P, hv, hodd]
  have hf : (∑ j ∈ Finset.univ.filter (fun j => ¬P j),
      ∑ i ∈ Finset.univ.filter (fun i => ¬K i), f i j) =
      ∑ j : Subtype Q, ∑ i ∈ Finset.univ.filter (fun i => ¬K i), f i j := by
    rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  rw [hf]; ring

lemma removal_identity (m n : ℝ) (h : Parameters τ b q R ε)
    (hk : K = border τ R (Gen.resc ℓ x)) (hf : Same K x y) :
    HF m n x - HF m n y =
      HF m n (restrictTo b (Gen.resc ℓ x) x) - HF m n (restrictTo b (Gen.resc ℓ x) y) +
        removedCost m n ℓ b K x y := by
  let f := fun i j => Gen.V m n ‖x i-x j‖ - Gen.V m n ‖y i-y j‖
  have h₁ := split_pairs (Hexagonal b (Gen.resc ℓ x)) K
    (fun i hi => by_contra fun hn => hi (free_kept h hk hn)) f
    (fun i j => by unfold f; rw [norm_sub_rev (x i), norm_sub_rev (y i)])
    (fun i j hi hj => by unfold f; rw [hf i hi, hf j hj, sub_self])
  unfold HF removedCost restrictTo
  simp only [f, Finset.sum_sub_distrib] at h₁ ⊢
  linarith only [h₁]

theorem removal_charge (hn : 2 < n) (hm : n < m) (ha : 0 < a)
    (hb : 0 < b) (hb' : b ≤ 1/50) :
    ∃ D : ℝ, 10 ≤ D ∧ ∀ {t τ q R ε C B L : ℝ}, 1 < t → a ≤ ell m n t →
      D ≤ R → 0 ≤ L → Parameters τ b q R ε →
      ∀ {N : ℕ} {K : Fin N → Prop} {x y : Fin N → Plane} {w : Bits},
      Function.Injective y → (∀ i, y i ∈ squareBox L) →
      K = border τ R (Gen.resc (ell m n t) x) →
      AtMean K τ b q R ε C B w (Gen.resc (ell m n t) x) (Gen.resc (ell m n t) y) →
      |removedCost m n (ell m n t) b K x y| ≤ cost m n t L y / 4 := by
  obtain ⟨J,hJ,h⟩ := charge_uniform hn hm
  obtain ⟨D,hD,hd⟩ := removal hn hm ha (show 0 < b^2 / (4*J) by positivity)
  refine ⟨D,hD,?_⟩
  intro t τ q R ε C B L ht hl hR hL hp N K x y w hi hy hk hmean
  have h₁ := hd hl hR hp hk hmean.forward
  have h₂ := (h hL ht hi hy).2.2 b hb hb'
  have h₃ := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmean.marked) (sq_nonneg b)).trans h₂
  refine h₁.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [h₃]

end LJ.Exp.Comparison
