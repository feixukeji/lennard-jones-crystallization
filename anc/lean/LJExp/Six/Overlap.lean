import LJExp.Six.Rigid

/-! # Edge areas agree on overlapping strips

Develop two parallel paths of length `k`, joined at their initial vertices.
Two choices of chart give the same displacements up to one common rotation.
Their determinant is therefore attached to the edge between the two initial
vertices. At an edge where no such bounded determinant exists, use zero.
-/

open scoped ComplexConjugate
noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Local

variable {ℓ r s : ℝ} {S : Config} {z w : Plane} {A B A' B' : Tile} {t : ℂ}

lemma Tile.rotation (ha : Good ℓ S z r A) (ha' : Good ℓ S z r A') :
    ∃ t : ℂ, Turn t ∧ A'.u = t * A.u := by
  obtain ⟨a,h,e⟩ := ha.2.2
  obtain ⟨b,g,f⟩ := ha'.2.2
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (by rw [h.unit]; exact one_ne_zero)
  exact ⟨b*a⁻¹, g.mul h.inv, by rw [e, f, ← mul_assoc, mul_assoc b, inv_mul_cancel₀ hn, mul_one]⟩

lemma Tile.follow (ha : Good ℓ S z r A) (ha' : Good ℓ S z r A')
    (hb : Good ℓ S w s B) (hb' : Good ℓ S w s B')
    (e : Link ℓ z w A B) (e' : Link ℓ z w A' B')
    (ht : Turn t) (hu : A'.u = t*A.u) :
    B'.u = t*B.u ∧ B'.F ℓ w - A'.F ℓ z = t * (B.F ℓ w - A.F ℓ z) := by
  obtain ⟨a,h,hb₁⟩ := rotation hb hb'
  have hv : B'.u = t*B.u := by
    have he : a = t := by
      apply h.mem.unique ht.mem
      rw [show ‖a-t‖ = ‖B'.u-t*B.u‖ by rw [hb₁, ← sub_mul, norm_mul, hb.1.norm, mul_one]]
      apply (norm_sub_le_norm_sub_add_norm_sub _ A'.u _).trans_lt
      have h1 : ‖A'.u - t*B.u‖ = ‖B.u-A.u‖ := by
        rw [hu, ← mul_sub, norm_mul, ht.unit, one_mul, norm_sub_rev]
      linarith [e.1, e'.1]
    rwa [← he]
  refine ⟨hv, ?_⟩
  have hx := closest_unique ha'.1.closest ha.1.closest
  have hy := closest_unique hb'.1.closest hb.1.closest
  have hlat : Lat (B'.F ℓ w - A'.F ℓ z - t * (B.F ℓ w - A.F ℓ z)) := by
    convert (hb'.2.1.sub ha'.2.1).sub (ht.mem.mul (hb.2.1.sub ha.2.1)) using 1
    unfold F
    rw [hx, hy, hu, hv]; ring
  have he : B'.F ℓ w - A'.F ℓ z - t * (B.F ℓ w - A.F ℓ z) = 0 := by
    apply hlat.unique Lat.zero
    rw [sub_zero, show B'.F ℓ w - A'.F ℓ z - t * (B.F ℓ w - A.F ℓ z) =
      (B'.F ℓ w - A'.F ℓ z - A'.u*(Z ℓ w - Z ℓ z)) -
        t*(B.F ℓ w - A.F ℓ z - A.u*(Z ℓ w - Z ℓ z)) by rw [hu]; ring]
    apply (norm_sub_le _ _).trans_lt
    rw [norm_mul, ht.unit, one_mul]
    linarith [e.2, e'.2]
  exact sub_eq_zero.mp he

variable {k : ℕ} {p p' : ℕ → Plane} {f f' : ℕ → ℝ} {a b : ℕ → Tile}

structure Track (ℓ : ℝ) (S : Config) (k : ℕ) (p : ℕ → Plane) (f : ℕ → ℝ)
    (a : ℕ → Tile) : Prop where
  good : ∀ i ≤ k, Tile.Good ℓ S (p i) (f i) (a i)
  link : ∀ i < k, Tile.Link ℓ (p i) (p (i+1)) (a i) (a (i+1))

def along (ℓ : ℝ) (p : ℕ → Plane) (a : ℕ → Tile) (i : ℕ) :=
  (a i).F ℓ (p i) - (a 0).F ℓ (p 0)

lemma Track.rotate (h : Track ℓ S k p f a) (h' : Track ℓ S k p f b)
    (ht : Turn t) (hu : (b 0).u = t*(a 0).u) : along ℓ p b k = t * along ℓ p a k := by
  have aux (i) (hi : i ≤ k) :
      (b i).u = t*(a i).u ∧ along ℓ p b i = t * along ℓ p a i := by
    induction i with
    | zero => exact ⟨hu, by simp [along]⟩
    | succ i ih =>
      obtain ⟨e, e'⟩ := ih (by omega)
      obtain ⟨v,v'⟩ := Tile.follow (h.good i (by omega)) (h'.good i (by omega))
        (h.good _ hi) (h'.good _ hi) (h.link i hi) (h'.link i hi) ht e
      refine ⟨v, ?_⟩
      unfold along at e' ⊢
      linear_combination v' + e'
  exact (aux k le_rfl).2

def Witness (ℓ : ℝ) (S : Config) (k : ℕ) (p p' : ℕ → Plane) (f f' : ℕ → ℝ) (d : ℝ) :=
  |d| ≤ 2 * k ∧ ∃ a b, Track ℓ S k p f a ∧ Track ℓ S k p' f' b ∧
    Tile.Link ℓ (p 0) (p' 0) (a 0) (b 0) ∧ det (along ℓ p a k) (along ℓ p' b k) = d

lemma det_rot (ht : Turn t) (u v : ℂ) : det (t*u) (t*v) = det u v := by
  have he : t * conj t = 1 := by rw [Complex.mul_conj, ← Complex.sq_norm, ht.unit]; norm_num
  unfold det
  rw [map_mul, show conj t * conj u * (t*v) = t * conj t * (conj u * v) by ring, he, one_mul]

lemma Witness.unique {d d' : ℝ} (h : Witness ℓ S k p p' f f' d)
    (h' : Witness ℓ S k p p' f f' d') : d = d' := by
  obtain ⟨_, a, b, ha, hb, e, rfl⟩ := h
  obtain ⟨_, a', b', ha', hb', e', rfl⟩ := h'
  obtain ⟨t, ht, hu⟩ := Tile.rotation (ha.good 0 (by omega)) (ha'.good 0 (by omega))
  have hv := (Tile.follow (ha.good 0 (by omega)) (ha'.good 0 (by omega)) (hb.good 0 (by omega))
    (hb'.good 0 (by omega)) e e' ht hu).1
  rw [ha.rotate ha' ht hu, hb.rotate hb' ht hv, det_rot ht]

open Classical in
def edge (ℓ : ℝ) (S : Config) (k : ℕ) (p p' : ℕ → Plane) (f f' : ℕ → ℝ) : ℝ :=
  if h : ∃ d, Witness ℓ S k p p' f f' d then h.choose else 0

lemma edge_le (ℓ : ℝ) (S : Config) (k : ℕ) (p p' : ℕ → Plane) (f f' : ℕ → ℝ) :
    |edge ℓ S k p p' f f'| ≤ 2 * k := by
  unfold edge
  split
  · rename_i h; exact h.choose_spec.1
  · rw [abs_zero]; positivity

lemma Witness.read {d : ℝ} (h : Witness ℓ S k p p' f f' d) : edge ℓ S k p p' f f' = d := by
  have e := Exists.intro d h
  rw [edge, dite_eq_left e]
  exact e.choose_spec.unique h

lemma small_det {u v : ℂ} (hu : ‖u‖ ≤ k) (hv : ‖v-u‖ ≤ 2) :
    |det u v| ≤ 2 * k := by
  have he : det u v = det u (v-u) := by simp [det]; ring
  rw [he, mul_comm]
  exact (det_le _ _).trans (mul_le_mul hu hv (norm_nonneg _) (by positivity))

end LJ.Exp.Six
