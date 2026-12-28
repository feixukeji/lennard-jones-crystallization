import LJExp.Vibration.Harmonic

/-! # Uniformity of the harmonic gap across the interval of spacings

Only the two scalar power coefficients depend on the spacing. This gives continuity
relative to the gradient form, uniformly in the size and even at zero frequency.
In particular the gap at the ground-state spacing extends to slightly larger spacings.
-/

open Set Filter Topology

namespace LJ.Exp.Vibration
open LJ LJ.Low

noncomputable section

variable {m n t tp ℓ a : ℝ} {M : ℕ} [NeZero M]

lemma ell_lower (hn : 2 < n) (hm : n < m) (ht : 0 < t) (h : t ≤ tp) :
    ell m n tp ≤ ell m n t :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht h (neg_nonpos.mpr (by positivity)))
    (Gen.spacing_pos hn hm).le

lemma ell_cont (m n : ℝ) (ht : 0 < t) : ContinuousAt (ell m n) t :=
  (continuousAt_id.rpow_const (Or.inl ht.ne')).const_mul _

def variationQ (m n ℓ a : ℝ) :=
  |am m n ℓ - am m n a| * qConst m + |an m n ℓ - an m n a| * qConst n

lemma variation_nonneg (hn : 2 < n) (hm : n < m) (ℓ a : ℝ) : 0 ≤ variationQ m n ℓ a := by
  have : 0 < m := by linarith
  unfold variationQ qConst; positivity

/-- A common estimate for sums on the torus, independent of the truncation. -/
lemma sum_bound (hn : 2 < n) (u : Tor M → Plane) (s : Finset NZ) {C : ℝ} (hc : 0 ≤ C)
    {F : NZ → Plane → ℝ} (hF : ∀ v d, |F v d| ≤ C * (wt n v * ‖d‖ ^ 2)) :
    |∑ v ∈ s, ∑ i, F v (diff u v.1 i)| ≤ C * weightSum n * gradSq u := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weighted_le hn s u) hc)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => hF _ _

lemma form_variation (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (ha : 0 < a)
    (u : Tor M → Plane) :
    |form m n ℓ u - form m n a u| ≤ variationQ m n ℓ a * weightSum n * gradSq u := by
  have h (v : NZ) (x : Plane) :
      |Q m n ℓ v x - Q m n a v x| ≤ variationQ m n ℓ a * (wt n v * ‖x‖ ^ 2) := by
    rw [Q_eq _ _ hl, Q_eq _ _ ha]
    refine le_trans (le_of_eq ?_) (combination_le hn hm (am m n ℓ - am m n a)
      (an m n ℓ - an m n a) v x)
    congr 1; ring
  simpa only [form, Finset.sum_sub_distrib] using
    sum_bound hn u (cut M) (variation_nonneg hn hm ℓ a) (F := fun v x => Q m n ℓ v x - Q m n a v x) h

lemma variation_small (hn : 2 < n) (hm : n < m) (ht : 0 < t) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ s in 𝓝 t, 0 < s ∧
      variationQ m n (ell m n s) (ell m n t) * weightSum n < c := by
  have he := ell_cont m n ht
  have hl := ell_pos hn hm ht
  have ha : ContinuousAt (fun s => am m n (ell m n s)) t :=
    ((he.rpow_const (Or.inl hl.ne')).const_mul _).div_const _
  have hb : ContinuousAt (fun s => an m n (ell m n s)) t :=
    ((he.rpow_const (Or.inl hl.ne')).const_mul _).div_const _
  have h : ContinuousAt (fun s => variationQ m n (ell m n s) (ell m n t) * weightSum n) t :=
    ((((ha.sub continuousAt_const).abs.mul_const _).add
      ((hb.sub continuousAt_const).abs.mul_const _))).mul_const _
  exact (eventually_gt_nhds ht).and (h.eventually (gt_mem_nhds (by simpa [variationQ] using hc)))

private def Gap (m n : ℝ) (s : Set ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] (u : Tor M → Plane),
    ∀ t ∈ s, c * gradSq u ≤ form m n (ell m n t) u

private lemma Gap.union {s t : Set ℝ} (hs : Gap m n s) (ht : Gap m n t) : Gap m n (s ∪ t) := by
  obtain ⟨c, hc, h⟩ := hs
  obtain ⟨b, hb, h'⟩ := ht
  refine ⟨min c b, lt_min hc hb, ?_⟩
  filter_upwards [h, h'] with M hM hM'
  intro inst u x hx
  rcases hx with hx | hx
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (gradSq_nonneg u)).trans (hM _ _ hx)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (gradSq_nonneg u)).trans (hM' _ _ hx)

private lemma Gap.subset {s t : Set ℝ} (ht : Gap m n t) (h : s ⊆ t) : Gap m n s := by
  obtain ⟨c, hc, h'⟩ := ht
  refine ⟨c, hc, ?_⟩
  filter_upwards [h'] with M hM
  intro inst u a ha
  exact hM u a (h ha)

private lemma local_gap (hn : 2 < n) (hm : n < m) (ht : 1 ≤ t) :
    ∃ s ∈ 𝓝 t, Gap m n s := by
  have ht' : 0 < t := by linarith
  have hl := ell_pos hn hm ht'
  obtain ⟨c, hc, h⟩ := form_lower hn hm hl (ell_le hn hm ht)
  refine ⟨_, variation_small hn hm ht' (half_pos hc), c / 2, half_pos hc, ?_⟩
  filter_upwards [h] with M hM
  intro inst u a ha
  obtain ⟨ha', he⟩ := ha
  have hv := (form_variation hn hm (ell_pos hn hm ha') hl u).trans
    (mul_le_mul_of_nonneg_right he.le (gradSq_nonneg u))
  linarith only [hM u, (abs_le.mp hv).1]

/-- Uniform in all real `t`, including a one-sided neighbourhood below one. -/
theorem uniform_gap (hn : 2 < n) (hm : n < m) (_htp : 1 < tp) :
    ∃ η c : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < c ∧ ∀ᶠ M : ℕ in atTop,
      ∀ [NeZero M] (u : Tor M → Plane) (t : ℝ), t ∈ Icc (1 - η) tp →
        c * gradSq u ≤ form m n (ell m n t) u := by
  have h : Gap m n (Icc 1 tp) := by
    refine isCompact_Icc.induction_on (p := Gap m n) ?_ (fun _ _ hsub h => h.subset hsub)
      (fun _ _ a b => a.union b) (fun t ht => ?_)
    · exact ⟨1, one_pos, Eventually.of_forall fun _ _ _ _ hx => False.elim hx⟩
    · obtain ⟨s, hs, h⟩ := local_gap hn hm ht.1
      exact ⟨s, mem_nhdsWithin_of_mem_nhds hs, h⟩
  obtain ⟨s, hs, hs'⟩ := local_gap hn hm (le_refl 1)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  let η := min (1 / 2) (r / 2)
  have hη : 0 < η := lt_min (by norm_num) (half_pos hr)
  have hη' : η ≤ r / 2 := min_le_right _ _
  have ht : Icc (1 - η) tp ⊆ s ∪ Icc 1 tp := by
    intro x hx
    rcases le_total 1 x with h | h
    · exact Or.inr ⟨h, hx.2⟩
    · refine Or.inl (hsub ?_)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1]
  obtain ⟨c, hc, hgap⟩ := (hs'.union h).subset ht
  exact ⟨η, c, hη, min_le_left _ _, hc, hgap⟩

end
end LJ.Exp.Vibration
