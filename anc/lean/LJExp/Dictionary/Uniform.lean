import LJExp.Dictionary.Vibration

/-! # Constants independent of the density parameter

The word length coefficient can be evaluated once at the smallest
spacing `ell m n tp`. The choices of the two mark tolerances, the
displacement tolerance and the collar can precede the choices of `β,L,N,s`.
-/

open Function MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Dictionary
open LJ LJ.Local

variable {N : ℕ} {m n tp κ : ℝ} {d : Box} {p : Geometry} {c : Fiber N}

def coefficient (m n tp δ : ℝ) := Labels.codeConst (aLJ/ell m n tp*2) δ

lemma coefficient_pos (m n tp δ : ℝ) : 0 < coefficient m n tp δ := Labels.codeConst_pos _ _

lemma code_mono {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (δ : ℝ) :
    Labels.codeConst x δ ≤ Labels.codeConst y δ := by
  have hd := d0_pos
  have he : Labels.packing x ≤ Labels.packing y := by
    unfold Labels.packing
    exact pow_le_pow_left₀ (by positivity) (by gcongr) _
  have hb : Labels.budget (Labels.allowance x) ≤ Labels.budget (Labels.allowance y) := by
    unfold Labels.budget Labels.allowance
    linarith
  unfold Labels.codeConst
  exact add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left hb (by norm_num)) _)
    (mul_le_mul_of_nonneg_right hb (by positivity))

lemma Fiber.Facts.uniform_length (f : c.Facts d p) (h : Regime d) (ht : d.t ≤ tp) :
    (c.w.val.length : ℝ) ≤ coefficient d.m d.n tp p.δ * Real.log (2*d.L) *
      (c.k + Labels.strain p.q (Gen.resc d.ℓ (c.Y d p))) := by
  have h0 := zero_lt_one.trans h.ht
  have hn : 0 < d.n := by linarith [h.hn]
  have ha := aLJ_pos
  have hl : ell d.m d.n tp ≤ d.ℓ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos h0 ht (neg_nonpos.mpr (by positivity))) h.ground.le
  have hl' := ell_pos h.hn h.hm (h0.trans_le ht)
  have he := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left ha.le hl' hl)
    (by norm_num : (0:ℝ) ≤ 2)
  have ht' := h.spacing
  have hb : 0 ≤ Real.log (2*d.L) := Real.log_nonneg (by linarith [h.side])
  exact f.length.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (code_mono (by positivity) he _) hb)
    (add_nonneg (Nat.cast_nonneg _) (Labels.strain_nonneg _ _)))

/-- For a given cutoff, choose the label geometry inside any positive
upper thresholds and beyond any prescribed lower threshold for `r`. -/
theorem parameters (hk : 0 < κ) {q τ₀ δ₀ τmax : ℝ} (hq : 0 < q) (hq' : q ≤ 1/50)
    (ht : 0 < τ₀) (ht' : τ₀ ≤ q) (hd : 0 < δ₀) (hm : 0 < τmax) (r₀ : ℝ) :
    ∃ p : Geometry, p.q = q ∧ p.τ₀ = τ₀ ∧ p.δ ≤ δ₀ ∧ r₀ ≤ p.r ∧ p.τ ≤ τmax ∧
      p.δ/(1-p.δ) ≤ κ := by
  let δ := min δ₀ (min (1/100) (min (q/10) (κ/2)))
  let τ := min τmax (min τ₀ (q/2))
  have h1 : δ ≤ 1/100 := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : δ ≤ q/10 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : δ ≤ κ/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h4 : τ ≤ q/2 := (min_le_right _ _).trans (min_le_right _ _)
  have h5 : τ ≤ τ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hc : δ/(1-δ) ≤ κ := by
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left h1 hk.le]
  exact ⟨⟨τ,τ₀,q,max 10 r₀,δ,by unfold τ; positivity,h5,ht'.trans hq',by linarith,
    hq',le_max_left _ _,by unfold δ; positivity,h1⟩,rfl,rfl,min_le_left _ _,le_max_right _ _,
    min_le_left _ _,hc⟩

end LJ.Exp.Dictionary
