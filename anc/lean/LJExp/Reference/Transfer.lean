import LJExp.Reference.Location
import LJExp.Comparison.Scale

/-! # Defect tests at a reference maximiser

One slightly larger test at the zero-temperature spacing controls all the
maximising spacings. The result is pointwise in the configuration, so
it applies also to a reward inside a finite-volume partition function.
-/

open Set MeasureTheory
namespace LJ.Exp.Reference
open LJ LJ.Local

variable {a R ε d q m n s t D : ℝ}

lemma regular_scale (ha : 0 < a) (hR : 0 < R) (hd : 0 < d) (hd' : d ≤ a / 4)
    (he : d ≤ ε) (hl : 0 < q) (hc : |q - 1| * (2 * R + a) ≤ d / 2)
    {ι : Type*} {x : ι → Plane} {i : ι} (hx : Gen.Regular a (2 * R) (d / 4) x i) :
    Gen.Regular a R ε (q • x) i := by
  have h₀ : |q - 1| * a ≤ d / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans hc
  have h₁ : |q - 1| ≤ 1 / 2 := le_of_mul_le_mul_right (by linarith) ha
  obtain ⟨h₂, h₃⟩ := abs_le.mp h₁
  have h₄ : 1 / 2 ≤ q := by linarith
  have h₅ : q ≤ 2 := by linarith
  obtain ⟨Q, π, hf, hg⟩ := hx
  have hfit (p : ℤ × ℤ) (hp : ‖triPoint a p‖ ≤ 2 * R + a) :
      ‖(q • x) (π p) - (q • x) i - Q (triPoint a p)‖ ≤ d := by
    have eq : (q • x) (π p) - (q • x) i - Q (triPoint a p) =
        q • (x (π p) - x i - Q (triPoint a p)) + (q - 1) • Q (triPoint a p) := by
      simp only [Pi.smul_apply]; module
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hl.le, Real.norm_eq_abs, Q.norm_map]
    have h₆ := mul_le_mul h₅ ((hf p hp).trans (min_le_left _ _)) (norm_nonneg _) (by norm_num)
    linarith only [h₆, (mul_le_mul_of_nonneg_left hp (abs_nonneg (q - 1))).trans hc]
  refine ⟨Q, π, fun p hp => (hfit p (by linarith)).trans (le_min he hd'), ?_⟩
  intro j hj
  have hj' : ‖x j - x i‖ ≤ 2 * R := by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg hl.le] at hj
    linarith only [hj, mul_le_mul_of_nonneg_right h₄ (norm_nonneg (x j - x i))]
  obtain ⟨p, hp, rfl⟩ := hg j hj'
  have h₆ := norm_le_norm_add_norm_sub ((q • x) (π p) - (q • x) i) (Q (triPoint a p))
  rw [Q.norm_map] at h₆
  exact ⟨p, by linarith only [hfit p hp, h₆, hj, hd', ha], rfl⟩

lemma ratio_close (hn : 2 < n) (hm : n < m) (hs : 0 < s) (ht : 1 < t) :
    |ell m n t / ell m n s - 1| * rT m n 1 ≤ |rT m n s - rT m n t| := by
  have h₁ := ell_pos hn hm hs
  have h₂ := ell_pos hn hm (zero_lt_one.trans ht)
  have h₃ := rho_mono hn hm one_pos ht.le
  let u := ell m n t / ell m n s
  have hu : 0 < u := div_pos h₂ h₁
  have eq : rT m n s - rT m n t = (u - 1) * ((u + 1) * rT m n t) := by
    have e : rT m n s = u ^ 2 * rT m n t := by unfold u rT; field_simp
    rw [e]; ring
  rw [eq, abs_mul, abs_of_pos (mul_pos (by positivity)
    (rT_pos hn hm (zero_lt_one.trans ht)))]
  exact mul_le_mul_of_nonneg_left (h₃.trans (le_mul_of_one_le_left
    (rT_pos hn hm (zero_lt_one.trans ht)).le (by linarith))) (abs_nonneg _)

theorem transfer (hn : 2 < n) (hm : n < m) (hR : 0 < R) (hε : 0 < ε) (hD : 0 < D) :
    ∃ ε' b : ℝ, 0 < ε' ∧ 1 ≤ b ∧ ∀ {χ : ℝ → ℝ} {κ η tp β t s : ℝ}, η ≤ 1 / 2 →
    b ≤ β → 1 < t → MaxControl m n χ κ η tp β t D →
    Comparison.Tested m n χ κ η tp β (muT m n t) s →
    ∀ {S : Config} {x : Plane}, DefectAt m n (ell m n s) R ε S x →
      DefectAt m n (ell m n t) (2 * R) ε' S x := by
  let a := Gen.spacing m n
  let d := min ε (a / 4)
  have ha : 0 < a := Gen.spacing_pos hn hm
  have hd : 0 < d := by unfold d; positivity
  have hr := rT_pos hn hm one_pos
  let δ := d / 2 / (2 * R + a) * rT m n 1
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨d / 4, max 1 (D / δ ^ 2), by positivity, le_max_left _ _, ?_⟩
  intro χ κ η tp β t s hη hb ht h hs S x hx
  have hs₀ : 0 < s := by linarith [hs.half_le hη]
  have h₁ : β * (rT m n s - rT m n t) ^ 2 ≤ D := by
    rcases hs with ⟨hs', he⟩ | ⟨hs', he⟩
    · have hst : s = t := le_antisymm (Rescale.mu_strict hn hm hs' ht he.le)
        (Rescale.mu_strict hn hm ht hs' he.ge)
      simpa [hst] using hD.le
    · exact h.2 s hs' he
  have hb₀ := zero_lt_one.trans_le ((le_max_left _ _).trans hb)
  have h₂ := (div_le_iff₀ (sq_pos_of_pos hδ)).mp ((le_max_right _ _).trans hb)
  have h₃ : |rT m n s - rT m n t| ≤ δ := by
    apply le_of_sq_le_sq _ hδ.le
    rw [sq_abs]
    exact le_of_mul_le_mul_left (h₁.trans h₂) hb₀
  have hc : |ell m n t / ell m n s - 1| * (2 * R + a) ≤ d / 2 :=
    (le_div_iff₀ (by positivity)).mp
      (le_of_mul_le_mul_right ((ratio_close hn hm hs₀ ht).trans h₃) hr)
  obtain ⟨hxS, hbad⟩ := hx
  refine ⟨hxS, fun hgood => hbad ?_⟩
  have hl := ell_pos hn hm (zero_lt_one.trans ht)
  have hl' := ell_pos hn hm hs₀
  have hreg := regular_scale ha hR hd (min_le_right _ _) (min_le_left ε _)
    (div_pos hl hl') hc hgood
  have he : ell m n t / ell m n s * (Gen.spacing m n / ell m n t) =
      Gen.spacing m n / ell m n s := by field_simp
  simpa only [Pi.smul_def, smul_smul, he] using hreg

end LJ.Exp.Reference
