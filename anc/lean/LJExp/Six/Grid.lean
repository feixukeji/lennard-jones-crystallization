import LJExp.Six.Develop

/-! # A chart on a sampled rectangle -/

noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Local

abbrev Field (α : Type) := ℕ → ℕ → α

variable {ℓ : ℝ} {S : Config} {N M : ℕ} {p : Field Plane} {r : Field ℝ}

structure Samples (ℓ : ℝ) (S : Config) (N M : ℕ) (p : Field Plane) (r : Field ℝ) : Prop where
  clean : ∀ i ≤ N, ∀ j ≤ M, Clean ℓ (r i j) S (p i j)
  nonneg : ∀ i j, 0 ≤ r i j
  small : ∀ i j, r i j ≤ 1 / 100000
  step₁ : ∀ i j, ‖p (i+1) j - p i j‖ ≤ ℓ/10
  step₂ : ∀ i j, ‖p i (j+1) - p i j‖ ≤ ℓ/10

structure Chart (ℓ : ℝ) (S : Config) (N M : ℕ) (p : Field Plane) (r : Field ℝ)
    (T : Field Tile) : Prop where
  good : ∀ i ≤ N, ∀ j ≤ M, Tile.Good ℓ S (p i j) (r i j) (T i j)
  link₁ : ∀ i < N, ∀ j ≤ M, Tile.Link ℓ (p i j) (p (i+1) j) (T i j) (T (i+1) j)
  link₂ : ∀ i ≤ N, ∀ j < M, Tile.Link ℓ (p i j) (p i (j+1)) (T i j) (T i (j+1))

theorem Samples.chart (h : Samples ℓ S N M p r) (hl : 0 < ℓ) : ∃ T, Chart ℓ S N M p r T := by
  classical
  obtain ⟨x, hx⟩ := Tile.ref_probe hl (h.clean 0 (by omega) 0 (by omega)) (h.nonneg _ _) (h.small _ _)
  let start : Tile := ⟨x,Tile.reference ℓ S (p 0 0) (r 0 0),0⟩
  let G := fun i j A => Tile.Good ℓ S (p i j) (r i j) A
  let step := fun i j a b (A : Tile) =>
    if e : ∃ B, G a b B ∧ Tile.Link ℓ (p i j) (p a b) A B then e.choose else start
  have spec {i j a b A} (g : G i j A) (ha : a ≤ N) (hb : b ≤ M)
      (hd : ‖p a b - p i j‖ ≤ ℓ/10) :
      G a b (step i j a b A) ∧ Tile.Link ℓ (p i j) (p a b) A (step i j a b A) := by
    have e := Tile.extend hl g (h.clean _ ha _ hb) (h.nonneg _ _) (h.small _ _) hd
    unfold step G
    rw [dite_eq_left e]
    exact e.choose_spec
  let col : ℕ → Tile := Nat.rec start fun i A => step i 0 (i+1) 0 A
  let T := fun i => (Nat.rec (motive := fun _ => Tile) (col i) fun j A => step i j i (j+1) A)
  have colgood (i : ℕ) (hi : i ≤ N) : G i 0 (col i) := by
    induction i with
    | zero => exact ⟨hx, Lat.zero, 1, Turn.one, (one_mul _).symm⟩
    | succ i ih => exact (spec (ih (by omega)) hi (Nat.zero_le _) (h.step₁ i 0)).1
  have good (i : ℕ) (hi : i ≤ N) (j : ℕ) (hj : j ≤ M) : G i j (T i j) := by
    induction j with
    | zero => exact colgood _ hi
    | succ j ih => exact (spec (ih (by omega)) hi hj (h.step₂ i j)).1
  have link (i : ℕ) (hi : i ≤ N) (j : ℕ) (hj : j < M) :
      Tile.Link ℓ (p i j) (p i (j+1)) (T i j) (T i (j+1)) :=
    (spec (good i hi j hj.le) hi hj (h.step₂ i j)).2
  refine ⟨T, good, fun i hi j hj => ?_, link⟩
  induction j with
  | zero => exact (spec (colgood i hi.le) hi (Nat.zero_le _) (h.step₁ i 0)).2
  | succ j ih =>
    exact Tile.square hl (good i hi.le j (by omega)) (good (i+1) hi j (by omega))
      (good i hi.le (j+1) hj) (good (i+1) hi (j+1) hj)
      (h.step₁ i j) (h.step₂ i j) (h.step₂ (i+1) j)
      (ih (by omega)) (link i hi.le j hj) (link (i+1) hi j hj)

def val (ℓ : ℝ) (p : Field Plane) (T : Field Tile) : Field ℂ :=
  fun i j => (T i j).F ℓ (p i j)

lemma step_bound {A B : Tile} {z w : Plane} {a b : ℝ}
    (hl : 0 < ℓ) (ha : Tile.Good ℓ S z a A) (_hb : Tile.Good ℓ S w b B)
    (hd : ‖w-z‖ ≤ ℓ/10) (he : Tile.Link ℓ z w A B) :
    ‖B.F ℓ w-A.F ℓ z‖ ≤ 1 := by
  have h1 := norm_le_norm_add_norm_sub' (B.F ℓ w-A.F ℓ z) (A.u*(Z ℓ w-Z ℓ z))
  have h2 := he.2
  have h3 : ‖A.u*(Z ℓ w-Z ℓ z)‖ ≤ 1/10 := by
    rw [norm_mul, ha.1.norm, one_mul, ← Z_sub, Z_norm hl, div_le_iff₀ hl]
    linarith
  linarith

lemma Chart.bound {T : Field Tile} (g : Chart ℓ S N M p r T) (h : Samples ℓ S N M p r)
    (hl : 0 < ℓ) (k i j : ℕ) (hi : i+k ≤ N) (hj : j ≤ M) :
    ‖val ℓ p T (i+k) j - val ℓ p T i j‖ ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.cast_succ]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (val ℓ p T (i+k) j) _).trans
    have h1 : ‖val ℓ p T (i+k+1) j - val ℓ p T (i+k) j‖ ≤ 1 :=
      step_bound hl (g.good (i+k) (by omega) _ hj) (g.good (i+k+1) hi _ hj)
        (h.step₁ _ _) (g.link₁ (i+k) hi _ hj)
    linarith [ih (by omega)]

end LJ.Exp.Six
