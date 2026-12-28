import LJExp.Six.Grid
import LJExp.Six.Area

/-! # Rigidity for the difference of a chart and its translate

Only the two rows of probes along a translated cell will be needed.
The area term can then be compared between overlapping strips.
-/

noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Local

variable {ℓ q : ℝ} {S : Config} {N k : ℕ} {p : Field Plane} {r : Field ℝ} {T : Field Tile}

def diff (k : ℕ) (F : Field ℂ) : Field ℂ := fun i j => F (i+k) j - F i j

def cost (k : ℕ) (r : Field ℝ) : Field ℝ := fun i j => r (i+k) j ^ 2 + r i j ^ 2

def four (f : Field ℝ) (i j : ℕ) := f i j + f (i+1) j + f i (j+1) + f (i+1) (j+1)

lemma step_error {a b : ℝ} {A B : Tile} {z w : Plane} (hl : 0 < ℓ)
    (ha : Tile.Good ℓ S z a A) (hb : Tile.Good ℓ S w b B)
    (hd : ‖w-z‖ ≤ ℓ/10) (he : Tile.Link ℓ z w A B) (v : ℂ) (hv : Z ℓ w-Z ℓ z = v) :
    ‖B.F ℓ w-A.F ℓ z-A.u*v‖^2 ≤ 1800*(a^2+b^2) ∧
    ‖B.F ℓ w-A.F ℓ z-B.u*v‖^2 ≤ 1800*(a^2+b^2) := by
  subst v
  obtain ⟨h1,h2⟩ := Tile.sharp hl ha hb hd he
  have h3 : ‖(B.u-A.u)*(Z ℓ w-Z ℓ z)‖ ≤ 10*(a+b) := by
    rw [norm_mul, ← Z_sub, Z_norm hl]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hl).mpr (by linarith))).trans h1
  have h4 : ‖B.F ℓ w-A.F ℓ z-B.u*(Z ℓ w-Z ℓ z)‖ ≤ 30*(a+b) := by
    rw [show B.F ℓ w-A.F ℓ z-B.u*(Z ℓ w-Z ℓ z) =
      (B.F ℓ w-A.F ℓ z-A.u*(Z ℓ w-Z ℓ z)) - (B.u-A.u)*(Z ℓ w-Z ℓ z) by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  constructor
  · nlinarith [pow_le_pow_left₀ (norm_nonneg _) h2 2, sq_nonneg (a-b)]
  · nlinarith [pow_le_pow_left₀ (norm_nonneg _) h4 2, sq_nonneg (a-b)]

lemma edge_difference {i j a b : ℕ} {v : ℂ}
    (hl : 0 < ℓ) (g : Chart ℓ S (N+k) N p r T)
    (hi : i ≤ N) (hj : j ≤ N) (ha : a ≤ N) (hb : b ≤ N)
    (h : ∀ l : ℕ, ‖p (a+l) b - p (i+l) j‖ ≤ ℓ/10 ∧ Z ℓ (p (a+l) b)-Z ℓ (p (i+l) j) = v)
    (e : ∀ l ≤ k, Tile.Link ℓ (p (i+l) j) (p (a+l) b) (T (i+l) j) (T (a+l) b)) :
    let D := diff k (val ℓ p T)
    let W := diff k (fun i j => (T i j).u)
    let E := 3600 * (cost k r i j + cost k r a b)
    ‖D a b-D i j-W i j*v‖^2 ≤ E ∧ ‖D i j-D a b-(-W a b)*v‖^2 ≤ E := by
  have est (l : ℕ) (hl' : l ≤ k) :=
    step_error hl (g.good (i+l) (by omega) j (by omega)) (g.good (a+l) (by omega) b (by omega))
      (h l).1 (e l hl') v (h l).2
  obtain ⟨h1,h2⟩ := est k le_rfl
  obtain ⟨h3,h4⟩ := est 0 (Nat.zero_le _)
  simp only [Nat.add_zero] at h3 h4
  let F := val ℓ p T
  have aux {x y : ℂ} (hx : ‖x‖^2 ≤ 1800*(r (i+k) j^2 + r (a+k) b^2))
      (hy : ‖y‖^2 ≤ 1800*(r i j^2 + r a b^2)) :
      ‖x-y‖^2 ≤ 3600*(cost k r i j+cost k r a b) := by
    unfold cost; linarith [sub_sq_bound x y]
  simp only [diff]
  constructor
  · rw [show (F (a+k) b-F a b)-(F (i+k) j-F i j)-((T (i+k) j).u-(T i j).u)*v =
        (F (a+k) b-F (i+k) j-(T (i+k) j).u*v)-(F a b-F i j-(T i j).u*v) by ring]
    exact aux h1 h3
  · rw [show (F (i+k) j-F i j)-(F (a+k) b-F a b)-(-((T (a+k) b).u-(T a b).u))*v =
        (F a b-F i j-(T a b).u*v)-(F (a+k) b-F (i+k) j-(T (a+k) b).u*v) by ring, norm_sub_rev]
    exact aux h2 h4

def loss (ℓ q : ℝ) (S : Config) (p : Field Plane) (k : ℕ) : Field ℝ :=
  fun i j => 1 - (product ℓ q (p (i+k) j) (p i j) S).re

structure Steps (ℓ : ℝ) (p : Field Plane) (v : ℂ) : Prop where
  low : 1/40 ≤ ‖v‖
  hor : ∀ i j, Z ℓ (p (i+1) j)-Z ℓ (p i j) = v
  ver : ∀ i j, Z ℓ (p i (j+1))-Z ℓ (p i j) = v * Complex.I

lemma cell_loss {v : ℂ} (hl : 0 < ℓ) (h : Samples ℓ S (N+k) N p r) (g : Chart ℓ S (N+k) N p r T)
    (hd : Steps ℓ p v) (hq : ∀ i j, r i j ≤ q) {i j : ℕ} (hi : i < N) (hj : j < N) :
    loss ℓ q S p k i j ≤ 640000 * flux (diff k (val ℓ p T)) i j +
      14000000000 * four (cost k r) i j := by
  let D := diff k (val ℓ p T)
  let W := diff k (fun i j => (T i j).u)
  let f := cost k r
  have hor (b) (hb : b ≤ N) :=
    edge_difference (i := i) (a := i+1) (j := b) (b := b) hl g hi.le hb hi hb
      (v := v) (fun l => by
        rw [Nat.add_right_comm]
        exact ⟨h.step₁ _ _, hd.hor _ _⟩)
      (fun l hl => by rw [Nat.add_right_comm]; exact g.link₁ _ (by omega) _ (by omega))
  have ver (a) (ha : a ≤ N) :=
    edge_difference (i := a) (a := a) (j := j) (b := j+1) hl g ha hj.le ha hj
      (v := v*Complex.I) (fun l => ⟨h.step₂ _ _, hd.ver _ _⟩)
      (fun l hl => g.link₂ _ (by omega) _ (by omega))
  have nn (a b) : 0 ≤ f a b := by unfold f cost; positivity
  have h1 : ‖W i j * v‖^2 ≤ 4 * flux D i j + 24*(3600 * four f i j) := by
    unfold flux
    refine cell_bound (q := -(W (i+1) (j+1)) * v) ?_ ?_ ?_ ?_
    · apply (hor j hj.le).1.trans
      unfold four; unfold f; linarith [nn i (j+1), nn (i+1) (j+1)]
    · rw [mul_assoc]
      apply (ver i hi.le).1.trans
      unfold four; unfold f; linarith [nn (i+1) j, nn (i+1) (j+1)]
    · apply (hor (j+1) hj).2.trans
      unfold four; unfold f; linarith [nn i j, nn (i+1) j]
    · rw [mul_assoc]
      apply (ver (i+1) hi).2.trans
      unfold four; unfold f; linarith [nn i j, nn i (j+1)]
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/40) hd.low 2
  rw [norm_mul, mul_pow] at h1
  have h3 : loss ℓ q S p k i j ≤ 30000 * (r i j ^ 2 + r (i+k) j ^ 2) + 100 * ‖W i j‖^2 :=
    (g.good i (by omega) j (by omega)).1.correlation
      (g.good (i+k) (by omega) j (by omega)).1 hl (hq _ _) (hq _ _)
  have h4 : r i j ^ 2 + r (i+k) j ^ 2 ≤ four f i j := by
    unfold four
    have e : f i j = r (i+k) j ^ 2 + r i j ^ 2 := rfl
    linarith [nn (i+1) j, nn i (j+1), nn (i+1) (j+1)]
  change loss ℓ q S p k i j ≤ 640000 * flux D i j + 14000000000 * four f i j
  linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖W i j‖), sq_nonneg (r i j), sq_nonneg (r (i+k) j)]

end LJ.Exp.Six
