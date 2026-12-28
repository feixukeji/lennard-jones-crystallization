import LJExp.Six.Overlap

/-! # Computing the four edge areas in a single strip -/

noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Local

variable {ℓ : ℝ} {S : Config} {k : ℕ} {p : Field Plane} {r : Field ℝ} {T : Field Tile}

def row {α : Type} (f : Field α) (i j : ℕ) := fun n => f (i+n) j
def move {α : Type} (f : Field α) (i j : ℕ) : Field α := fun a b => f (i+a) (j+b)

def edgeAt (ℓ : ℝ) (S : Config) (p : Field Plane) (r : Field ℝ) (k i j a b : ℕ) :=
  edge ℓ S k (row p i j) (row p a b) (row r i j) (row r a b)

def hor (ℓ : ℝ) (S : Config) (p : Field Plane) (r : Field ℝ) (k : ℕ) : Field ℝ :=
  fun i j => edgeAt ℓ S p r k i j (i+1) j

def ver (ℓ : ℝ) (S : Config) (p : Field Plane) (r : Field ℝ) (k : ℕ) : Field ℝ :=
  fun i j => edgeAt ℓ S p r k i j i (j+1)

lemma hor_le (ℓ : ℝ) (S : Config) (p : Field Plane) (r : Field ℝ) (k i j : ℕ) :
    |hor ℓ S p r k i j| ≤ 2*k := edge_le _ _ _ _ _ _ _

lemma ver_le (ℓ : ℝ) (S : Config) (p : Field Plane) (r : Field ℝ) (k i j : ℕ) :
    |ver ℓ S p r k i j| ≤ 2*k := edge_le _ _ _ _ _ _ _

lemma chart_track (g : Chart ℓ S (1+k) 1 p r T) {i j} (hi : i ≤ 1) (hj : j ≤ 1) :
    Track ℓ S k (row p i j) (row r i j) (row T i j) := by
  refine ⟨fun a ha => g.good (i+a) (by omega) j hj, fun a ha => ?_⟩
  simp only [row, ← Nat.add_assoc]
  exact g.link₁ (i+a) (by omega) j hj

lemma along_row (ℓ : ℝ) (p : Field Plane) (T : Field Tile) (i j k : ℕ) :
    along ℓ (row p i j) (row T i j) k = diff k (val ℓ p T) i j := by
  simp only [along, row, Nat.add_zero, diff, val]

lemma chart_edge (hl : 0 < ℓ) (h : Samples ℓ S (1+k) 1 p r) (g : Chart ℓ S (1+k) 1 p r T)
    {i j a b : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1)
    (e : ∀ l ≤ k, ‖p (a+l) b - p (i+l) j‖ ≤ ℓ/10 ∧
      Tile.Link ℓ (p (i+l) j) (p (a+l) b) (T (i+l) j) (T (a+l) b)) :
    edgeAt ℓ S p r k i j a b =
      det (diff k (val ℓ p T) i j) (diff k (val ℓ p T) a b) := by
  have h1 (l) (hl' : l ≤ k) : ‖val ℓ p T (a+l) b - val ℓ p T (i+l) j‖ ≤ 1 :=
    step_bound hl (g.good (i+l) (by omega) j hj) (g.good (a+l) (by omega) b hb)
      (e _ hl').1 (e _ hl').2
  have h0 := h1 0 (Nat.zero_le _)
  simp only [Nat.add_zero] at h0
  apply Witness.read
  refine ⟨small_det (g.bound h hl k i j (by omega) hj) ?_, _, _,
    chart_track g hi hj, chart_track g ha hb, (e _ (Nat.zero_le _)).2, by rw [along_row, along_row]⟩
  unfold diff
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (by linarith [h1 k le_rfl])

lemma flux_eq (hl : 0 < ℓ) (h : Samples ℓ S (1+k) 1 p r) (g : Chart ℓ S (1+k) 1 p r T) :
    flux (diff k (val ℓ p T)) 0 0 = curl (hor ℓ S p r k) (ver ℓ S p r k) 0 0 := by
  have hx (j) (hj : j ≤ 1) := chart_edge hl h g (i := 0) (j := j) (a := 1) (b := j)
    (by decide) hj le_rfl hj (fun l hl' => by
      rw [zero_add, Nat.add_comm 1]
      exact ⟨h.step₁ l j, g.link₁ l (by omega) j hj⟩)
  have hy (i) (hi : i ≤ 1) := chart_edge hl h g (i := i) (j := 0) (a := i) (b := 1)
    hi (by decide) hi le_rfl (fun l hl' => ⟨h.step₂ _ _, g.link₂ (i+l) (by omega) 0 (by decide)⟩)
  simp only [flux, curl, hor, ver, zero_add, hx _ le_rfl, hx 0 (by decide), hy _ le_rfl, hy 0 (by decide)]

lemma row_move {α : Type} (f : Field α) (i j a b : ℕ) :
    row (move f i j) a b = row f (i+a) (j+b) := by
  funext n; simp only [row, move, Nat.add_assoc]

lemma flux_move (ℓ : ℝ) (S : Config) (p : Field Plane) (r : Field ℝ) (k i j : ℕ) :
    curl (hor ℓ S (move p i j) (move r i j) k) (ver ℓ S (move p i j) (move r i j) k) 0 0 =
      curl (hor ℓ S p r k) (ver ℓ S p r k) i j := by
  simp only [curl, hor, ver, edgeAt, row_move, Nat.add_zero, Nat.zero_add]

lemma loss_move (ℓ q : ℝ) (S : Config) (p : Field Plane) (k i j : ℕ) :
    loss ℓ q S (move p i j) k 0 0 = loss ℓ q S p k i j := by
  simp only [loss, move, Nat.add_zero, Nat.zero_add]

lemma cost_move (r : Field ℝ) (k i j : ℕ) :
    four (cost k (move r i j)) 0 0 = four (cost k r) i j := by
  simp only [four, cost, move, Nat.add_zero, Nat.zero_add, Nat.add_assoc]

end LJ.Exp.Six
