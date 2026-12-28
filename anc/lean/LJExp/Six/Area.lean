import LJExp.Six.Probe

/-! # A discrete area identity for differences of charts

On each triangle twice the signed area of the pair of edge vectors
controls the conformal part, up to a squared antiholomorphic error.
On summing the two triangles of every cell, only boundary terms remain.
-/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace LJ.Exp.Six

def det (u v : ℂ) := (conj u * v).im

lemma det_le (u v : ℂ) : |det u v| ≤ ‖u‖ * ‖v‖ := by
  have h := Complex.abs_im_le_norm (conj u * v)
  rwa [norm_mul, RCLike.norm_conj] at h

lemma det_rev (u v : ℂ) : det v u = -det u v := by
  simp [det]; ring

lemma area_triangle (a b c : ℂ) :
    2 * (det a b + det b c + det c a) =
    ‖b-a‖^2 + ‖c-a‖^2 - ‖(b-a)*Complex.I - (c-a)‖^2 := by
  simp only [det, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
  ring

lemma sum_sq (a b : ℂ) : ‖a+b‖^2 ≤ 2*(‖a‖^2 + ‖b‖^2) := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2, sq_nonneg (‖a‖-‖b‖)]

lemma sub_sq_bound (a b : ℂ) : ‖a-b‖^2 ≤ 2*(‖a‖^2 + ‖b‖^2) := by
  simpa only [sub_eq_add_neg, norm_neg] using sum_sq a (-b)

lemma tri_bound (a b c p : ℂ) :
    ‖p‖^2 ≤ 4 * (det a b + det b c + det c a) +
      6 * (‖b-a-p‖^2 + ‖c-a-p*Complex.I‖^2) := by
  have h1 := sub_sq_bound (b-a) (b-a-p)
  rw [sub_sub_cancel] at h1
  have h2 := sub_sq_bound ((b-a-p)*Complex.I) (c-a-p*Complex.I)
  rw [show (b-a-p)*Complex.I - (c-a-p*Complex.I) = (b-a)*Complex.I-(c-a) by ring,
    norm_mul, Complex.norm_I, mul_one] at h2
  linarith [area_triangle a b c, sq_nonneg ‖c-a‖, sq_nonneg ‖c-a-p*Complex.I‖]

lemma cell_bound {a b c d p q : ℂ} {e : ℝ}
    (h1 : ‖b-a-p‖^2 ≤ e) (h2 : ‖c-a-p*Complex.I‖^2 ≤ e)
    (h3 : ‖c-d-q‖^2 ≤ e) (h4 : ‖b-d-q*Complex.I‖^2 ≤ e) :
    ‖p‖^2 ≤ 4 * ((det b d - det a c) - (det c d - det a b)) + 24*e := by
  have h := tri_bound a b c p
  have g := tri_bound d c b q
  rw [det_rev a c] at h
  rw [det_rev c d, det_rev b c] at g
  linarith [sq_nonneg ‖q‖]

def cells (N : ℕ) (f : ℕ → ℕ → ℝ) := ∑ i ∈ range N, ∑ j ∈ range N, f i j

lemma cells_const (N : ℕ) (x : ℝ) : cells N (fun _ _ => x) = (N:ℝ)^2 * x := by
  simp [cells]; ring

lemma cells_add (N : ℕ) (f g : ℕ → ℕ → ℝ) :
    cells N (fun i j => f i j + g i j) = cells N f + cells N g := by
  simp only [cells, sum_add_distrib]

lemma cells_mul (N : ℕ) (x : ℝ) (f : ℕ → ℕ → ℝ) :
    cells N (fun i j => x * f i j) = x * cells N f := by
  simp only [cells, mul_sum]

lemma cells_mono {N : ℕ} {f g : ℕ → ℕ → ℝ}
    (h : ∀ i < N, ∀ j < N, f i j ≤ g i j) : cells N f ≤ cells N g :=
  sum_le_sum fun i hi => sum_le_sum fun j hj => h i (mem_range.mp hi) j (mem_range.mp hj)

def flux (D : ℕ → ℕ → ℂ) (i j : ℕ) :=
  (det (D (i+1) j) (D (i+1) (j+1)) - det (D i j) (D i (j+1))) -
  (det (D i (j+1)) (D (i+1) (j+1)) - det (D i j) (D (i+1) j))

def curl (X Y : ℕ → ℕ → ℝ) (i j : ℕ) :=
  (Y (i+1) j - Y i j) - (X i (j+1) - X i j)

theorem total_curl {X Y : ℕ → ℕ → ℝ} {K : ℝ}
    (hX : ∀ i j, |X i j| ≤ K) (hY : ∀ i j, |Y i j| ≤ K) (N : ℕ) :
    cells N (curl X Y) ≤ 4 * N * K := by
  have e : cells N (curl X Y) = (∑ j ∈ range N, (Y N j - Y 0 j)) -
      ∑ i ∈ range N, (X i N - X i 0) := by
    unfold cells
    change (∑ i ∈ range N, ∑ j ∈ range N,
      ((Y (i+1) j - Y i j) - (X i (j+1) - X i j))) = _
    simp only [sum_sub_distrib]
    congr 1
    · rw [sum_comm, sum_comm (f := fun i j => Y i j), ← sum_sub_distrib]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_sub_distrib, sum_range_sub (fun i => Y i j)]
    · rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_sub_distrib, sum_range_sub (X i)]
  rw [e, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ range N, 4 * K := by
      refine sum_le_sum fun i _ => ?_
      linarith [(abs_le.mp (hY N i)).2, (abs_le.mp (hY 0 i)).1,
        (abs_le.mp (hX i N)).1, (abs_le.mp (hX i 0)).2]
    _ = _ := by simp; ring

end LJ.Exp.Six
