import LJExp.Reward
import LJExp.Statements

/-! # A uniform static estimate from two endpoint spacings

After rescaling a configuration to a common lattice, its pair potential
is linear in `t` and `t^(m/n)`. The same is true for the chemical
potential and for pressure times area. Interpolate between `1` and a
fixed parameter strictly beyond the compact interval. The coefficient
of the first endpoint stays positive, so the local-order estimate at
the ground-state spacing applies uniformly, including its `ε⁻²` rate.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Low LJ.Local LJ.LowStatement

variable {m n t s A B R ε μ₂ : ℝ} {N : ℕ}

structure Mix (m n t s A B : ℝ) : Prop where
  lin : t = A + B*s
  pow : t^(m/n) = A + B*s^(m/n)

lemma mixing (hn : 2 < n) (hm : n < m) (hμ : Gen.e m n < μ₂) :
    ∃ s a : ℝ, 1 < s ∧ 0 < a ∧ ∀ t, 1 < t → muT m n t ≤ μ₂ →
      ∃ A B, a ≤ A ∧ 0 < B ∧ Mix m n t s A B := by
  obtain ⟨u, ⟨hu, he⟩, _⟩ := exists_unique_t hn hm hμ
  let s := u + 1
  let p := m/n - 1
  have hp : 0 < p := sub_pos.mpr ((one_lt_div (by linarith)).mpr hm)
  have hsu : u < s := by unfold s; linarith
  have hs := hu.trans hsu
  have hu0 : 0 < u := by linarith
  have hs0 := hu0.trans hsu
  have h1 := Real.rpow_lt_rpow hu0.le hsu hp
  have h2 : 1 < s^p := Real.one_lt_rpow hs hp
  refine ⟨s, (s^p-u^p)/(s^p-1), hs, div_pos (by linarith) (by linarith),
    fun t ht hμt => ?_⟩
  have ht0 : 0 < t := by linarith
  have htu : t ≤ u := by
    by_contra! h
    have hc := mul_pos (mul_pos (abs_e hn hm).2 (show 0 < m / 2 by linarith)) (sub_pos.mpr h)
    linarith [muT_rate hn hm hu.le h.le]
  have h3 := Real.rpow_le_rpow ht0.le htu hp.le
  have h4 := Real.one_lt_rpow ht hp
  have h5 := sub_pos.mpr h2
  refine ⟨t * (s^p-t^p)/(s^p-1), t*(t^p-1)/(s*(s^p-1)),
    (div_le_div_iff_of_pos_right h5).mpr (by nlinarith),
    div_pos (mul_pos ht0 (by linarith)) (by positivity), ?_, ?_⟩
  · field_simp; ring
  · have aux (x : ℝ) (hx : 0 < x) : x^(m/n) = x * x^p := by
      unfold p; rw [Real.rpow_sub_one hx.ne', mul_div_cancel₀ _ hx.ne']
    rw [aux t ht0, aux s hs0]
    field_simp
    ring

lemma Mix.mu (h : Mix m n t s A B) (hn : 2 < n) (hm : n < m) (ht : 0 < t) (hs : 0 < s) :
    muT m n t = A * Gen.e m n + B * muT m n s := by
  rw [← muT_one hn hm, muT_eq hn hm ht, muT_eq hn hm one_pos, muT_eq hn hm hs,
    Real.one_rpow, h.pow, h.lin]
  ring

lemma Mix.press (h : Mix m n t s A B) (hn : 2 < n) (hm : n < m) (ht : 0 < t) (hs : 0 < s) :
    pT m n t = B * pT m n s * (ell m n s / ell m n t)^2 := by
  have g : gT m n t = B * gT m n s := by
    rw [gT_eq hn hm ht, gT_eq hn hm hs, h.pow, h.lin]; ring
  have ht' := ell_pos hn hm ht
  have hs' := ell_pos hn hm hs
  unfold pT rT
  rw [g]
  field_simp

def scale (c : ℝ) (x : Fin N → Plane) := fun i => c • x i

lemma Mix.energy (h : Mix m n t s A B) (hn : 2 < n) (hm : n < m) (ht : 0 < t) (hs : 0 < s)
    (x : Fin N → Plane) :
    Gen.energy m n x = A * Gen.energy m n (scale (Gen.spacing m n / ell m n t) x) +
      B * Gen.energy m n (scale (ell m n s / ell m n t) x) := by
  have hn0 : n ≠ 0 := by linarith
  have ha := Gen.spacing_pos hn hm
  have ht' := ell_pos hn hm ht
  have pair (i j : Fin N) :
      Gen.V m n (dist (x i) (x j)) =
      A * Gen.V m n (dist (scale (Gen.spacing m n / ell m n t) x i)
        (scale (Gen.spacing m n / ell m n t) x j)) +
      B * Gen.V m n (dist (scale (ell m n s / ell m n t) x i)
        (scale (ell m n s / ell m n t) x j)) := by
    let d := dist (scale (Gen.spacing m n / ell m n t) x i)
      (scale (Gen.spacing m n / ell m n t) x j)
    have aux (u : ℝ) (hu : 0 < u) :
        Gen.V m n (dist (scale (ell m n u / ell m n t) x i) (scale (ell m n u / ell m n t) x j)) =
          (n * (u^(m/n) * d^(-m)) - m * (u * d^(-n))) / (m-n) := by
      have he : dist (scale (ell m n u / ell m n t) x i) (scale (ell m n u / ell m n t) x j) =
          u^(-(1/n)) * d := by
        unfold d scale
        simp only [dist_eq_norm, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (div_pos (ell_pos hn hm hu) ht').le,
          Real.norm_of_nonneg (div_pos ha ht').le]
        unfold ell
        ring
      have hd : 0 ≤ d := dist_nonneg
      rw [he, Gen.V, Real.mul_rpow (by positivity) hd, Real.mul_rpow (by positivity) hd,
        ← Real.rpow_mul hu.le, ← Real.rpow_mul hu.le, show -(1/n) * -m = m/n by ring,
        show -(1/n) * -n = 1 by field_simp, Real.rpow_one]
    have h1 := aux t ht
    rw [div_self ht'.ne', show scale 1 x = x by funext a; simp [scale]] at h1
    rw [h1, aux s hs]
    change _ = A * Gen.V m n d + _
    generalize d = d'
    rw [Gen.V, h.pow, h.lin]
    ring
  unfold Gen.energy
  simp only [pair, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma count_tuple {ℓ L : ℝ} {x : Fin N → Plane} (hi : Function.Injective x) :
    (defectCount m n ℓ R ε (Local.square 0 L) (cf x)).toReal ≤
      Gen.nDefective (Gen.spacing m n) R ε (scale (Gen.spacing m n / ℓ) x) := by
  classical
  let y := scale (Gen.spacing m n / ℓ) x
  let F := {i | ¬ Gen.Regular (Gen.spacing m n) R ε y i}
  have sub : (Local.square 0 L ∩ {p | Exp.DefectAt m n ℓ R ε (cf x) p}) ∩
      (cf x).1 ⊆ x '' F := by
    rintro _ ⟨⟨_, ⟨hx, hbad⟩⟩, ⟨i, rfl⟩⟩
    refine ⟨i, fun h => ?_, rfl⟩
    obtain ⟨Q, π, h1, h2⟩ := h
    apply hbad
    refine ⟨Q, fun p => ⟨x (π p), mem_range_self _⟩, h1, ?_⟩
    rintro ⟨_, ⟨j, rfl⟩⟩ hj
    obtain ⟨p, hp, he⟩ := h2 j hj
    exact ⟨p, hp, Subtype.ext (congrArg x he)⟩
  have hf := (F.toFinite.image x)
  unfold defectCount Config.meas
  rw [Measure.restrict_apply' (cf x).measurableSet_carrier]
  have hc := measure_mono (μ := Measure.count) sub
  rw [Measure.count_apply_finite _ hf, ← Set.ncard_eq_toFinset_card _ hf,
    Set.ncard_image_of_injective _ hi, ← Nat.card_coe_set_eq] at hc
  have h := ENNReal.toReal_mono (by finiteness) hc
  rw [ENNReal.toReal_natCast] at h
  exact h

end LJ.Exp.Six
