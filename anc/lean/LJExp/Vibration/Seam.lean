import LJExp.Vibration.Product

/-! # Energy error on replacing a large torus by a product of small tori -/

open MeasureTheory

namespace LJ.Exp.Vibration
open LJ LJ.Low

noncomputable section

variable {M N P : ℕ} [NeZero M] [NeZero N] [NeZero P]
variable {m n κ β ℓ A B : ℝ} {χ : ℝ → ℝ}

def BondBound (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ A : ℝ) :=
  ∀ v : NZ, ∀ d : Plane, |Wz m n χ κ β (triPoint ℓ v.1) d| ≤ A * wt n v * ‖d‖ ^ 2

open Classical in
def toll (n A : ℝ) (h : N * M = P) (v : NZ) (i : Tor N) (j : Tor M) (u : Tor P → Plane) :=
  if good v j then 0 else
    A * wt n v * ((‖block h u i (j + offset M v.1)‖ ^ 2 + ‖block h u i j‖ ^ 2) +
      (‖u (join h (i,j) + offset P v.1)‖ ^ 2 + ‖block h u i j‖ ^ 2))

def cost (n A : ℝ) (h : N * M = P) (u : Tor P → Plane) :=
  (∑ v ∈ cut P, ∑ i, ∑ j, toll n A h v i j u) + mass M / 2 * massSq u

private lemma row_error (hA : 0 ≤ A) (hw : BondBound m n χ κ β ℓ A)
    (h : N * M = P) (v : NZ) (i : Tor N) (j : Tor M) (u : Tor P → Plane) :
    let W := Wz m n χ κ β (triPoint ℓ v.1)
    |(if v ∈ cut M then W (diff (block h u i) v.1 j) else 0) -
      W (diff u v.1 (join h (i,j)))| ≤ 2 * toll n A h v i j u := by
  classical
  intro W
  by_cases hj : good v j
  · rw [toll, ite_eq_left hj, ite_eq_left hj.1]
    simp [diff, block, join_add h i hj]
  rw [toll, ite_eq_right hj]
  have ha := mul_nonneg hA (wt_pos n v).le
  have h₁ : |(if v ∈ cut M then W (diff (block h u i) v.1 j) else 0)| ≤
      A * wt n v * (2 * (‖block h u i (j + offset M v.1)‖ ^ 2 + ‖block h u i j‖ ^ 2)) := by
    split
    · exact (hw v _).trans (mul_le_mul_of_nonneg_left (norm_sq_sub_le _ _) ha)
    · rw [abs_zero]; exact mul_nonneg ha (by positivity)
  have h₂ : |W (diff u v.1 (join h (i,j)))| ≤
      A * wt n v * (2 * (‖u (join h (i,j) + offset P v.1)‖ ^ 2 + ‖block h u i j‖ ^ 2)) :=
    (hw v _).trans (mul_le_mul_of_nonneg_left (norm_sq_sub_le _ _) ha)
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem block_error (hA : 0 ≤ A) (hw : BondBound m n χ κ β ℓ A)
    (h : N * M = P) (u : Tor P → Plane) :
    |blockEnergy m n χ κ β ℓ h u - Kper m n χ κ β ℓ P u| ≤ cost n A h u := by
  classical
  let W := fun v : NZ => Wz m n χ κ β (triPoint ℓ v.1)
  let f := fun v : NZ => fun i j => if v ∈ cut M then W v (diff (block h u i) v.1 j) else 0
  let g := fun v : NZ => fun i j => W v (diff u v.1 (join h (i,j)))
  have es : (cut P).filter (· ∈ cut M) = cut M := by
    ext v
    exact Finset.mem_filter.trans ⟨And.right, fun hv => ⟨cut_subset h hv, hv⟩⟩
  have e₁ (i : Tor N) :
      Kper m n χ κ β ℓ M (block h u i) = 1 / 2 * ∑ v ∈ cut P, ∑ j, f v i j := by
    rw [Kper_eq]
    have he (v : NZ) : (∑ j, f v i j) = if v ∈ cut M then
        (∑ j, W v (diff (block h u i) v.1 j)) else 0 := by
      by_cases hv : v ∈ cut M <;> simp only [f, hv, ite_true, ite_false, Finset.sum_const_zero]
    simp only [he, ← Finset.sum_filter, es, W]
  have e₂ : (∑ i, massSq (block h u i)) = massSq u := by
    rw [massSq, ← (join h).sum_comp (fun a => ‖u a‖ ^ 2),
      Fintype.sum_prod_type (α₁ := Tor N) (α₂ := Tor M)]
    rfl
  have e₃ : blockEnergy m n χ κ β ℓ h u =
      1 / 2 * (∑ v ∈ cut P, ∑ i, ∑ j, f v i j) + mass M / 2 * massSq u := by
    unfold blockEnergy energy
    simp only [e₁, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, e₂]
    rw [Finset.sum_comm]
    ring
  have e₄ : Kper m n χ κ β ℓ P u = 1 / 2 * ∑ v ∈ cut P, ∑ i, ∑ j, g v i j := by
    rw [Kper_eq]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← (join h).sum_comp (fun i => W v (diff u v.1 i)), Fintype.sum_prod_type]
  have h₁ : |∑ v ∈ cut P, ∑ i, ∑ j, (f v i j - g v i j)| ≤
      ∑ v ∈ cut P, ∑ i, ∑ j, 2 * toll n A h v i j u := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)))
    exact row_error hA hw h _ _ _ _
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h₁
  have h₂ := mul_nonneg (half_pos (mass_pos M)).le (massSq_nonneg u)
  rw [e₃, e₄, cost, abs_le]
  obtain ⟨h₃, h₄⟩ := abs_le.mp h₁
  constructor <;> linarith only [h₂, h₃, h₄]

/-- Integrability and an upper bound for the integral, propagated through finite sums. -/
structure Mean {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (f : Ω → ℝ) (b : ℝ) : Prop where
  int : Integrable f ν
  le : ∫ x, f x ∂ν ≤ b

namespace Mean

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {f g : Ω → ℝ} {a b : ℝ}

lemma add (hf : Mean ν f a) (hg : Mean ν g b) : Mean ν (fun x => f x + g x) (a+b) :=
  ⟨hf.int.fun_add hg.int, by rw [integral_add hf.int hg.int]; exact add_le_add hf.le hg.le⟩

lemma mul (hf : Mean ν f a) (hb : 0 ≤ b) : Mean ν (fun x => b * f x) (b*a) :=
  ⟨hf.int.const_mul _, by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hf.le hb⟩

lemma mono (hf : Mean ν f a) (h : a ≤ b) : Mean ν f b := ⟨hf.int, hf.le.trans h⟩

lemma sum {ι : Type} (s : Finset ι) {F : ι → Ω → ℝ} {C : ι → ℝ} (h : ∀ i, Mean ν (F i) (C i)) :
    Mean ν (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, C i) := by
  refine ⟨integrable_finsetSum s (fun i _ => (h i).int), ?_⟩
  rw [integral_finsetSum s (fun i _ => (h i).int)]
  exact Finset.sum_le_sum fun i _ => (h i).le

end Mean

open Classical in
lemma cost_mean {ν : Measure (Tor P → Plane)} (hn : 2 < n) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs : ∀ i : Tor P, Mean ν (fun u => ‖u i‖ ^ 2) B) (h : N * M = P) :
    Mean ν (cost n A h) ((32 * A * weightSum n + 5000) * B * (P : ℝ) ^ 2 / M) := by
  classical
  have hM : 1 ≤ (M : ℝ) := by exact_mod_cast NeZero.one_le
  have hM' : 0 < (M : ℝ) := by linarith
  have hp : (P : ℝ) = (N : ℝ) * M := by exact_mod_cast h.symm
  have hm : Mean ν (fun u => mass M / 2 * massSq u) (5000 * B * (P : ℝ) ^ 2 / M) := by
    refine ((Mean.sum Finset.univ hs).mul (half_pos (mass_pos M)).le).mono ?_
    rw [Finset.sum_const, Finset.card_univ, card_tor, nsmul_eq_mul, Nat.cast_pow, mass]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hM (show 0 ≤ B * (P : ℝ) ^ 2 by positivity)]
  have hj (v : NZ) (i : Tor N) (j : Tor M) : Mean ν (toll n A h v i j)
      ((if good v j then 0 else 1) * (A * wt n v * (4 * B))) := by
    unfold toll
    by_cases h' : good v j
    · simp only [h', ite_true, zero_mul]
      exact ⟨integrable_zero _ _ _, by simp⟩
    simp only [h', ite_false, one_mul, block]
    have h₁ := (hs (join h (i, j + offset M v.1))).add (hs (join h (i,j)))
    have h₂ := (hs (join h (i,j) + offset P v.1)).add (hs (join h (i,j)))
    refine ((h₁.add h₂).mul (mul_nonneg hA (wt_pos n v).le)).mono ?_
    exact le_of_eq (by ring)
  have hv (v : NZ) : Mean ν (fun u => ∑ i, ∑ j, toll n A h v i j u)
      (rad v * wt n v * (32 * A * B * (P : ℝ) ^ 2 / M)) := by
    refine (Mean.sum Finset.univ fun i => Mean.sum Finset.univ (hj v i)).mono ?_
    rw [Finset.sum_const, Finset.card_univ, card_tor, nsmul_eq_mul, Nat.cast_pow,
      ← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (seam_sum M v)
      (mul_nonneg (mul_nonneg hA (wt_pos n v).le) (by positivity))) (sq_nonneg (N : ℝ))).trans_eq ?_
    rw [hp]
    field_simp
    ring
  refine ((Mean.sum (cut P) hv).add hm).mono ?_
  rw [← Finset.sum_mul]
  refine (add_le_add_left (mul_le_mul_of_nonneg_right (rad_weight_sum hn (cut P))
    (show 0 ≤ 32 * A * B * (P : ℝ) ^ 2 / M by positivity)) _).trans_eq ?_
  ring

end
end LJ.Exp.Vibration
