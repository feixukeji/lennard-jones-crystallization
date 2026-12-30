import LJExp.Vibration.Coercive

/-! # Harmonic compression

The negative logarithmic derivative of the harmonic form is a positive
multiple of the same form at a shorter spacing. The change of spacing
amounts to multiplying the parameter `t` by a constant at least one.
-/

open Filter Set Topology

namespace LJ.Exp.Vibration.Stress
open LJ LJ.Low

variable {m n ℓ s tp : ℝ}

private lemma scaled_Q (m n : ℝ) (hl : 0 < ℓ) (hs : 0 < s) (v : NZ) (d : Plane) :
    Q m n (s * ℓ) v d =
      s ^ (-m-2) * (am m n ℓ * powerQ m v d) -
      s ^ (-n-2) * (an m n ℓ * powerQ n v d) := by
  rw [Q_eq m n (mul_pos hs hl)]
  simp only [am, an, Real.mul_rpow hs.le hl.le]
  ring

private lemma harmonic_scale (hn : 2 < n) (hm : n < m) :
    ∃ b A : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 < A ∧
      A * b ^ (-m-2) = m + 2 ∧ A * b ^ (-n-2) = n + 2 := by
  have hn' : 0 < n := by linarith
  have hm' := hn'.trans hm
  have hmn := sub_pos.mpr hm
  let r := (m + 2) / (n + 2)
  have hr : 1 ≤ r := (one_le_div (by positivity : 0 < n + 2)).mpr (by linarith)
  have hr' := one_pos.trans_le hr
  let b := r ^ (-(1 / (m - n)))
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (neg_nonpos.mpr (by positivity))
  have h : b ^ (-(m-n)) = r := by
    unfold b
    rw [← Real.rpow_mul hr'.le, show -(1 / (m - n)) * -(m - n) = 1 by field_simp,
      Real.rpow_one]
  refine ⟨b, (n+2) / b ^ (-n-2), hb, hb', by positivity, ?_, div_mul_cancel₀ _ (by positivity)⟩
  rw [show -m-2 = -(m-n) + (-n-2) by ring, Real.rpow_add hb, h]
  unfold r
  field_simp

private lemma Q_deriv {b A : ℝ} (hb : 0 < b) (hl : 0 < ℓ)
    (h₁ : A * b ^ (-m-2) = m + 2) (h₂ : A * b ^ (-n-2) = n + 2) (v : NZ) (d : Plane) :
    HasDerivAt (fun s : ℝ => Q m n (s * ℓ) v d) (-(A * Q m n (b * ℓ) v d)) 1 := by
  have hd (p : ℝ) : HasDerivAt (fun s : ℝ => s ^ p) p 1 := by
    simpa using! (hasDerivAt_id' (1 : ℝ)).rpow_const (p := p) (Or.inl one_ne_zero)
  have h := ((hd (-m-2)).mul_const (am m n ℓ * powerQ m v d)).fun_sub
    ((hd (-n-2)).mul_const (an m n ℓ * powerQ n v d))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [scaled_Q m n hl hb, mul_sub, ← mul_assoc A, ← mul_assoc A, h₁, h₂]
    ring
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hs
    exact scaled_Q m n hl hs v d

/-- Uniform compression bounds for the harmonic part of `Kper`. -/
theorem harmonic (hn : 2 < n) (hm : n < m) (htp : 1 < tp) :
    ∃ η c C : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < c ∧ 0 ≤ C ∧
      ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] {t : ℝ}, t ∈ Icc (1 - η) tp →
        ∀ u : Tor M → Plane, ∃ D : ℝ,
          HasDerivAt (fun s : ℝ => form m n (s * ell m n t) u / 4) (-D) 1 ∧
          c * gradSq u ≤ D ∧ D ≤ C * gradSq u := by
  obtain ⟨b, A, hb, hb', hA, h₁, h₂⟩ := harmonic_scale hn hm
  have hn' : 0 < n := by linarith
  let r := b ^ (-n)
  have hr : 1 ≤ r := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb' (by linarith)
  have hr' := one_pos.trans_le hr
  have htp' := one_pos.trans htp
  have hrtp : 1 < r * tp := htp.trans_le (le_mul_of_one_le_left htp'.le hr)
  obtain ⟨η, c, hη, hη', hc, hg⟩ := uniform_gap hn hm hrtp
  let a := ell m n (r * tp)
  have ha : 0 < a := ell_pos hn hm (mul_pos hr' htp')
  have hQ := sizeQ_nonneg hn hm a
  have hw := weightSum_nonneg n
  refine ⟨η, A / 4 * c, A / 4 * (sizeQ m n a * weightSum n),
    hη, hη', by positivity, by positivity, ?_⟩
  filter_upwards [hg] with M hM
  intro inst t ht u
  have ht' : 0 < t := by linarith [ht.1]
  have hrt : r * t ∈ Icc (1 - η) (r * tp) :=
    ⟨ht.1.trans (le_mul_of_one_le_left ht'.le hr), mul_le_mul_of_nonneg_left ht.2 hr'.le⟩
  have e : ell m n (r * t) = b * ell m n t := by
    rw [ell, ell, Real.mul_rpow hr'.le ht'.le]
    unfold r
    rw [← Real.rpow_mul hb.le, show -n * -(1 / n) = 1 by field_simp, Real.rpow_one]
    ring
  have hl := ell_pos hn hm ht'
  have lo := hM u (r * t) hrt
  have hi := form_upper hn hm ha (ell_lower hn hm (mul_pos hr' ht') hrt.2) u
  rw [e] at lo hi
  refine ⟨A / 4 * form m n (b * ell m n t) u, ?_, ?_, ?_⟩
  · have hd : HasDerivAt (fun s : ℝ => form m n (s * ell m n t) u)
        (∑ v ∈ cut M, ∑ i, -(A * Q m n (b * ell m n t) v (diff u v.1 i))) 1 :=
      HasDerivAt.fun_sum fun v _ => HasDerivAt.fun_sum fun i _ => Q_deriv hb hl h₁ h₂ v _
    refine (hd.div_const 4).congr_deriv ?_
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, form]
    ring
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left lo (by positivity)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hi (by positivity)

end LJ.Exp.Vibration.Stress
