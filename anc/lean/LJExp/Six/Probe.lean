import LJExp.Six.Frame

/-! # Frames at probes and the sixfold correlation loss -/

open Set
open scoped ComplexConjugate
noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Local

variable {ℓ q r s : ℝ} {S : Config} {u v : ℂ} {x y z z' : Plane}

structure Probe (ℓ : ℝ) (S : Config) (z : Plane) (r : ℝ) (x : Plane) (u : ℂ) : Prop where
  closest : IsClosest ℓ S.1 z x
  hex : Exp.HexAt ℓ r S.1 x
  gap : ∀ y ∈ S.1, ‖y - x‖ ≤ 3 / 2 * ℓ → ‖y - x‖ ≤ 13 / 10 * ℓ
  norm : ‖u‖ = 1
  nonneg : 0 ≤ r
  small : r ≤ 1 / 100000
  aligns : ∀ y ∈ nbrs ℓ S.1 x, ∃ a, Turn a ∧ ‖u * Z ℓ (y - x) - a‖ ≤ 10 * r

lemma Clean.probe (h : Clean ℓ r S z) (hl : 0 < ℓ) (hr : 0 ≤ r) (hr' : r ≤ 1 / 100000) :
    ∃ x u, Probe ℓ S z r x u := by
  obtain ⟨x, hx, he, gap⟩ := h
  obtain ⟨ν, _, hν, h1, h2, h3⟩ := he.2
  obtain ⟨u, hu, h4⟩ := cone hl hr (by linarith) h1 h2 h3
  refine ⟨x, u, hx, he, gap, hu, hr, hr', fun y hy => ?_⟩
  rw [← hν] at hy
  obtain ⟨k, rfl⟩ := hy
  exact h4 k

lemma Probe.turn (h : Probe ℓ S z r x u) {a : ℂ} (ha : Turn a) :
    Probe ℓ S z r x (a*u) := by
  refine ⟨h.closest, h.hex, h.gap, by rw [norm_mul, ha.unit, h.norm, one_mul],
    h.nonneg, h.small, fun y hy => ?_⟩
  obtain ⟨b, hb, hd⟩ := h.aligns y hy
  refine ⟨a*b, ha.mul hb, ?_⟩
  rwa [mul_assoc, ← mul_sub, norm_mul, ha.unit, one_mul]

lemma unit_lip (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (n : ℕ) :
    ‖u^n - v^n‖ ≤ n * ‖u-v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show u^(n+1) - v^(n+1) = u^n*(u-v)+(u^n-v^n)*v by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_pow, hu, hv, one_pow, one_mul, mul_one, Nat.cast_succ]
    linarith

lemma bond_close (hl : 0 < ℓ) (hu : ‖u‖ = 1) (hx : x ≠ 0)
    {a : ℂ} (ha : Turn a) (h : ‖u * Z ℓ x - a‖ ≤ 10 * r) :
    ‖bond x - conj (u ^ 6)‖ ≤ 120 * r := by
  let b := toC x / (‖x‖ : ℂ)
  have hn : ‖b‖ = 1 := by
    unfold b
    rw [norm_div, norm_toC, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hx)]
  have he : Z ℓ x = b * ((‖x‖ / ℓ : ℝ) : ℂ) := by
    unfold Z b
    push_cast
    have hn' : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
    rw [← mul_div_assoc, div_mul_cancel₀ _ hn']
  have h1 := (abs_norm_sub_norm_le (u * Z ℓ x) a).trans h
  rw [norm_mul, hu, one_mul, Z_norm hl, ha.unit] at h1
  have h2 : ‖u*b - a‖ ≤ 20 * r := by
    have e : u*b - u*Z ℓ x = -(u*b) * (((‖x‖/ℓ - 1 : ℝ) : ℂ)) := by
      rw [he]; push_cast; ring
    have hi := norm_sub_le_norm_sub_add_norm_sub (u*b) (u*Z ℓ x) a
    rw [e, norm_mul, norm_neg, norm_mul, hu, hn, Complex.norm_real, Real.norm_eq_abs,
      one_mul, one_mul] at hi
    linarith
  have hu6 : ‖u ^ 6‖ = 1 := by rw [norm_pow, hu, one_pow]
  have h3 := unit_lip (u := u*b) (by rw [norm_mul, hu, hn, one_mul]) ha.unit 6
  rw [ha.six, mul_pow] at h3
  change ‖b ^ 6 - conj (u ^ 6)‖ ≤ _
  have e : u ^ 6 * conj (u ^ 6) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hu6]; norm_num
  rw [← one_mul ‖_ - _‖, ← hu6, ← norm_mul, mul_sub, e]
  norm_num at h3
  linarith

lemma norm_sq_diff (u v : ℂ) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u * conj v).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma Probe.loss (h : Probe ℓ S z r x u) (hl : 0 < ℓ) (hq : r ≤ q) :
    1 - (markAt ℓ q S.1 z * conj (conj (u^6))).re ≤ 7200 * r ^ 2 := by
  obtain ⟨hx, ν, hi, hr, hl', hs, hc⟩ := h.hex
  have he : Exp.HexAt ℓ q S.1 x :=
    ⟨hx, ν, hi, hr, fun k => (hl' k).trans hq, fun k => (hs k).trans hq, hc⟩
  have hv (k) : ν k ∈ nbrs ℓ S.1 x := hr ▸ mem_range_self k
  have point (k) : 1 - 7200 * r ^ 2 ≤ (bond (ν k - x) * conj (conj (u^6))).re := by
    obtain ⟨a, ha, hne⟩ := h.aligns _ (hv k)
    have h0 := sub_ne_zero.mpr (hv k).2.1
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (bond_close hl h.norm h0 ha hne) 2
    rw [norm_sq_diff, norm_bond _ h0, RCLike.norm_conj, norm_pow, h.norm] at h1
    linarith
  rw [mark_eq h.closest, psi_eq he hi hr, mul_assoc, Finset.sum_mul]
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun k _ => point k
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  simp only [Complex.mul_re (1 / 6) _, Complex.re_sum]
  norm_num at h2 ⊢
  linarith

lemma loss_chain {a b c : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ = 1) :
    1 - (a * conj b).re ≤ 2 * (1 - (a * conj c).re + (1 - (b * conj c).re)) := by
  have h := norm_sub_le_norm_sub_add_norm_sub a c b
  rw [norm_sub_rev c b] at h
  have h1 : ‖a-b‖^2 ≤ 2 * (‖a-c‖^2 + ‖b-c‖^2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖a-c‖ - ‖b-c‖)]
  rw [norm_sq_diff, norm_sq_diff, norm_sq_diff, hc] at h1
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) ha 2, pow_le_pow_left₀ (norm_nonneg _) hb 2]

lemma Probe.correlation (h : Probe ℓ S z r x u) (h' : Probe ℓ S z' s y v)
    (hl : 0 < ℓ) (hr : r ≤ q) (hs : s ≤ q) :
    1 - (product ℓ q z' z S).re ≤ 30000 * (r^2+s^2) + 100 * ‖v-u‖^2 := by
  let a := markAt ℓ q S.1 z'
  let b := markAt ℓ q S.1 z
  have ha : ‖a‖ ≤ 1 := norm_mark _ _ _ _
  have hb : ‖b‖ ≤ 1 := norm_mark _ _ _ _
  have hu : ‖conj (u^6)‖ = 1 := by rw [RCLike.norm_conj, norm_pow, h.norm, one_pow]
  have hv : ‖conj (v^6)‖ = 1 := by rw [RCLike.norm_conj, norm_pow, h'.norm, one_pow]
  have h1 := loss_chain ha hb hu
  have h2 := loss_chain ha hu.le hv
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (unit_lip h'.norm h.norm 6) 2
  have h4 := norm_sq_diff (conj (u^6)) (conj (v^6))
  rw [hu, hv, ← map_sub, RCLike.norm_conj, norm_sub_rev] at h4
  norm_num at h3
  change 1 - (a * conj b).re ≤ _
  unfold a b at *
  linarith [h.loss hl hr, h'.loss hl hs, sq_nonneg r, sq_nonneg s, sq_nonneg ‖v-u‖]

end LJ.Exp.Six
