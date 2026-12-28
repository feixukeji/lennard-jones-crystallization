import LJExp.Six.Probe

/-! # Developing the frames on a rectangular grid

The value of the inverse chart is the lattice coordinate of the particle
plus the rotated offset of the probe from its particle. Discreteness of the
lattice improves a coarse compatibility check to a local strain estimate.
-/

open Set
noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Local

variable {ℓ q r s : ℝ} {S : Config} {u v : ℂ} {x y z w : Plane}

lemma Probe.nbr (h : Probe ℓ S z r x u) (h' : Probe ℓ S w s y v)
    (hd : ‖w-z‖ ≤ ℓ/10) (hne : y ≠ x) : y ∈ nbrs ℓ S.1 x := by
  refine ⟨h'.closest.1, hne, h.gap y h'.closest.1 ?_⟩
  have h1 := norm_sub_le_norm_sub_add_norm_sub y w x
  have h2 := norm_sub_le_norm_sub_add_norm_sub w z x
  rw [norm_sub_rev z x] at h2
  linarith [h.closest.2.1, h'.closest.2.1]

lemma Probe.common (h : Probe ℓ S z r x u) (h' : Probe ℓ S w s y v) (hd : ‖w-z‖ ≤ ℓ/10) :
    ∃ d a b : ℂ, Turn a ∧ Turn b ∧ ‖u*d-a‖ ≤ 10*r ∧ ‖v*d-b‖ ≤ 10*s := by
  by_cases he : y = x
  · subst y
    obtain ⟨ν, _, hr, _⟩ := h.hex.2
    have hv : ν 0 ∈ nbrs ℓ S.1 x := hr ▸ mem_range_self 0
    obtain ⟨a, ha, h1⟩ := h.aligns _ hv
    obtain ⟨b, hb, h2⟩ := h'.aligns _ hv
    exact ⟨_, a, b, ha, hb, h1, h2⟩
  obtain ⟨a, ha, h1⟩ := h.aligns _ (h.nbr h' hd he)
  obtain ⟨b, hb, h2⟩ := h'.aligns _ (h'.nbr h (by rwa [norm_sub_rev]) (Ne.symm he))
  refine ⟨_, a, -b, ha, hb.neg, h1, ?_⟩
  rw [Z_sub] at h2 ⊢
  rwa [show v*(Z ℓ y-Z ℓ x) - -b =
    -(v*(Z ℓ x-Z ℓ y)-b) by ring, norm_neg]

lemma Probe.align (h : Probe ℓ S z r x u) (h' : Probe ℓ S w s y v) (hd : ‖w-z‖ ≤ ℓ/10) :
    ∃ t : ℂ, Turn t ∧ ‖t*v-u‖ ≤ 10*(r+s) := by
  obtain ⟨d, a, b, ha, hb, h1, h2⟩ := h.common h' hd
  refine ⟨a*b⁻¹, ha.mul hb.inv, ?_⟩
  have h3 : (a*b⁻¹*v-u)*b = v * (a-u*d) + u*(v*d-b) := by
    have : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb.unit]; norm_num)
    field_simp; ring
  rw [← mul_one ‖_ - _‖, ← hb.unit, ← norm_mul, h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, h.norm, h'.norm, one_mul, one_mul, norm_sub_rev a]
  linarith

lemma Probe.round (h : Probe ℓ S z r x u) (h' : Probe ℓ S w s y v) (hd : ‖w-z‖ ≤ ℓ/10) :
    ∃ b, Lat b ∧ ‖b-u*(Z ℓ y-Z ℓ x)‖ ≤ 10*r := by
  by_cases e : y = x
  · exact ⟨0, Lat.zero, by simp [e, h.nonneg]⟩
  obtain ⟨a, ha, h1⟩ := h.aligns _ (h.nbr h' hd e)
  exact ⟨a, ha.mem, by rwa [norm_sub_rev, ← Z_sub]⟩

structure Tile where
  x : Plane
  u : ℂ
  a : ℂ
deriving Inhabited

namespace Tile
variable {A B C E : Tile}

open Classical in
/-- Fix one reference phase at each probe. The six possible rotations of this
phase suffice for all overlapping charts. No chart is integrated. -/
def reference (ℓ : ℝ) (S : Config) (z : Plane) (r : ℝ) :=
  if h : ∃ u, ∃ x, Probe ℓ S z r x u then h.choose else 0

lemma ref_probe (hl : 0 < ℓ) (h : Clean ℓ r S z) (hr : 0 ≤ r) (hr' : r ≤ 1/100000) :
    ∃ x, Probe ℓ S z r x (reference ℓ S z r) := by
  obtain ⟨x,u,hu⟩ := h.probe hl hr hr'
  have H : ∃ u, ∃ x, Probe ℓ S z r x u := ⟨u,x,hu⟩
  rw [reference, dite_eq_left H]
  exact H.choose_spec

def Good (ℓ : ℝ) (S : Config) (z : Plane) (r : ℝ) (A : Tile) :=
  Probe ℓ S z r A.x A.u ∧ Lat A.a ∧ ∃ t, Turn t ∧ A.u = t * reference ℓ S z r

def F (A : Tile) (ℓ : ℝ) (z : Plane) := A.a + A.u*(Z ℓ z-Z ℓ A.x)

def Link (ℓ : ℝ) (z w : Plane) (A B : Tile) :=
  ‖B.u-A.u‖ ≤ 1/100 ∧ ‖B.F ℓ w-A.F ℓ z-A.u*(Z ℓ w-Z ℓ z)‖ ≤ 1/100

lemma err (A B : Tile) (ℓ : ℝ) (z w : Plane) :
    B.F ℓ w-A.F ℓ z-A.u*(Z ℓ w-Z ℓ z) =
      (B.a-A.a-A.u*(Z ℓ B.x-Z ℓ A.x)) + (B.u-A.u)*(Z ℓ w-Z ℓ B.x) := by
  unfold F; ring

lemma offset (hl : 0 < ℓ) (h : Good ℓ S z r A) : ‖Z ℓ z-Z ℓ A.x‖ ≤ 1 := by
  rw [← Z_sub, Z_norm hl, div_le_iff₀ hl, norm_sub_rev]
  linarith [h.1.closest.2.1]

lemma basic (hl : 0 < ℓ) (_h : Good ℓ S z r A) (g : Good ℓ S w s B)
    (h1 : ‖B.u-A.u‖ ≤ 10*(r+s)) (h2 : ‖B.a-A.a-A.u*(Z ℓ B.x-Z ℓ A.x)‖ ≤ 10*r) :
    ‖B.F ℓ w-A.F ℓ z-A.u*(Z ℓ w-Z ℓ z)‖ ≤ 20*(r+s) := by
  rw [err]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  linarith [mul_le_of_le_one_right (norm_nonneg (B.u-A.u)) (offset hl g), g.1.nonneg]

lemma extend (hl : 0 < ℓ) (h : Good ℓ S z r A) (g : Clean ℓ s S w)
    (hs : 0 ≤ s) (hs' : s ≤ 1/100000) (hd : ‖w-z‖ ≤ ℓ/10) :
    ∃ B, Good ℓ S w s B ∧ Link ℓ z w A B := by
  let v := reference ℓ S w s
  obtain ⟨y, hy⟩ := ref_probe hl g hs hs'
  obtain ⟨t, ht, h1⟩ := h.1.align hy hd
  obtain ⟨b, hb, h2⟩ := h.1.round hy hd
  let B : Tile := ⟨y, t*v, A.a+b⟩
  have hg : Good ℓ S w s B := ⟨hy.turn ht, h.2.1.add hb, t, ht, rfl⟩
  have h3 : ‖B.a-A.a-A.u*(Z ℓ B.x-Z ℓ A.x)‖ ≤ 10*r := by
    simpa only [B, add_sub_cancel_left] using h2
  exact ⟨B, hg, h1.trans (by linarith [h.1.small]),
    (basic hl h hg h1 h3).trans (by linarith [h.1.small])⟩

lemma sharp (hl : 0 < ℓ) (h : Good ℓ S z r A) (g : Good ℓ S w s B)
    (hd : ‖w-z‖ ≤ ℓ/10) (e : Link ℓ z w A B) :
    ‖B.u-A.u‖ ≤ 10*(r+s) ∧ ‖B.F ℓ w-A.F ℓ z-A.u*(Z ℓ w-Z ℓ z)‖ ≤ 20*(r+s) := by
  obtain ⟨t, ht, h1⟩ := h.1.align g.1 hd
  have ht1 : t = 1 := by
    apply ht.mem.unique Lat.one
    rw [show ‖t-1‖ = ‖t*B.u-B.u‖ by rw [← sub_one_mul, norm_mul, g.1.norm, mul_one]]
    apply (norm_sub_le_norm_sub_add_norm_sub _ A.u _).trans_lt
    rw [norm_sub_rev A.u]
    linarith [h.1.small, g.1.small, e.1]
  rw [ht1, one_mul] at h1
  refine ⟨h1, basic hl h g h1 ?_⟩
  obtain ⟨b, hb, h2⟩ := h.1.round g.1 hd
  have ha : B.a-A.a = b := by
    apply (g.2.1.sub h.2.1).unique hb
    let c := A.u*(Z ℓ B.x-Z ℓ A.x)
    let d := (B.u-A.u)*(Z ℓ w-Z ℓ B.x)
    have h3 := e.2
    rw [err] at h3
    have h4 : ‖d‖ ≤ 1/100 := by
      unfold d
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (offset hl g)).trans e.1
    have h5 : ‖B.a-A.a-c‖ ≤ 2/100 := by
      have h6 := norm_sub_le (B.a-A.a-c+d) d
      rw [add_sub_cancel_right] at h6
      change ‖B.a-A.a-c+d‖ ≤ _ at h3
      linarith
    apply (norm_sub_le_norm_sub_add_norm_sub _ c _).trans_lt
    rw [norm_sub_rev c]
    change ‖b-c‖ ≤ _ at h2
    linarith [h.1.small]
  rwa [ha]

lemma small (hl : 0 < ℓ) (h : Good ℓ S z r A) (g : Good ℓ S w s B)
    (hd : ‖w-z‖ ≤ ℓ/10) (e : Link ℓ z w A B) :
    ‖B.u-A.u‖ ≤ 1/1000 ∧ ‖B.F ℓ w-A.F ℓ z-A.u*(Z ℓ w-Z ℓ z)‖ ≤ 1/1000 := by
  obtain ⟨e1, e2⟩ := sharp hl h g hd e
  constructor <;> linarith [h.1.small, g.1.small]

lemma square (hl : 0 < ℓ) {c d : Plane} {s' t : ℝ}
    (ha : Good ℓ S z r A) (hb : Good ℓ S w s B)
    (hc : Good ℓ S c s' C) (he : Good ℓ S d t E)
    (hab : ‖w-z‖ ≤ ℓ/10) (hac : ‖c-z‖ ≤ ℓ/10) (hbe : ‖d-w‖ ≤ ℓ/10)
    (eab : Link ℓ z w A B) (eac : Link ℓ z c A C) (ebe : Link ℓ w d B E) :
    Link ℓ c d C E := by
  obtain ⟨b1,b2⟩ := small hl ha hb hab eab
  obtain ⟨c1,c2⟩ := small hl ha hc hac eac
  obtain ⟨e1,e2⟩ := small hl hb he hbe ebe
  have hbc : ‖B.u-C.u‖ ≤ 2/1000 := by
    have h := norm_sub_le_norm_sub_add_norm_sub B.u A.u C.u
    rw [norm_sub_rev A.u] at h
    linarith
  refine ⟨by linarith [norm_sub_le_norm_sub_add_norm_sub E.u B.u C.u], ?_⟩
  have h1 : ‖(B.u-C.u)*(Z ℓ d-Z ℓ w)‖ ≤ 2/1000 := by
    rw [norm_mul, ← Z_sub, Z_norm hl]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hl).mpr (by linarith))).trans hbc
  have h2 : ‖(C.u-A.u)*(Z ℓ c-Z ℓ w)‖ ≤ 1/1000 := by
    rw [norm_mul, ← Z_sub, Z_norm hl]
    apply le_trans _ c1
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [div_le_one hl]
    have h := norm_sub_le_norm_sub_add_norm_sub c z w
    rw [norm_sub_rev z w] at h
    linarith
  rw [show E.F ℓ d-C.F ℓ c-C.u*(Z ℓ d-Z ℓ c) =
      ((E.F ℓ d-B.F ℓ w-B.u*(Z ℓ d-Z ℓ w)) +
       (B.F ℓ w-A.F ℓ z-A.u*(Z ℓ w-Z ℓ z)) -
       (C.F ℓ c-A.F ℓ z-A.u*(Z ℓ c-Z ℓ z))) +
       ((B.u-C.u)*(Z ℓ d-Z ℓ w)+(C.u-A.u)*(Z ℓ c-Z ℓ w)) by ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_add_le _ _)).trans ?_)
  refine (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans ?_
  linarith

end Tile
end LJ.Exp.Six
