import LJExp.Pinned.Omit

/-! # Uniform comparison for a lattice region with holes -/

open MeasureTheory Filter Set
noncomputable section
namespace LJ.Exp.Pinned
open LJ Vibration

variable {M : ℕ} [NeZero M] {m n κ β ℓ c A A' tp : ℝ} {χ : ℝ → ℝ}

lemma cut_continuous (m n : ℝ) (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8)
    (hb : 0 < β) (hl : 0 < ℓ) (P : Tor M → Prop) [DecidablePred P] (D : Mask M) :
    Continuous (cutEnergy m n χ κ β ℓ P D) := by
  have hK := continuous_Kper m n hχ hk hk' hb hl M
  have hd : Continuous (deleted m n χ κ β ℓ D) := by
    unfold deleted
    refine continuous_const.mul (continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun i _ => ?_)
    by_cases h : D v i
    · simp only [h,ite_true]
      exact (continuous_Wz m n hχ hk hk' hb (Low.triPoint_ne_zero hl v.2)).comp
        (show Continuous (fun u : Tor M → Plane => diff u v.1 i) by unfold diff; fun_prop)
    · simp only [h,ite_false]; exact continuous_const
  exact (hK.comp (extend_cont P)).sub (hd.comp (extend_cont P))

private lemma remove_long {R : ℕ}
    (hn : 2 < n) (hc : 0 < c) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hr : tail n R * (2*A) ≤ c) (hr' : tail n R * (2*A') ≤ c)
    (hw : BondBound m n χ κ β ℓ A) (hw' : secondBound m n χ κ β ℓ A')
    (hK : Continuous (Kper m n χ κ β ℓ M))
    (h₀ : ∀ u, 2*c * gradSq u ≤ Kper m n χ κ β ℓ M u)
    (hs : ∀ u v : Tor M → Plane, 2*c * gradSq v ≤
      Kper m n χ κ β ℓ M (u+v) + Kper m n χ κ β ℓ M (u-v) - 2 * Kper m n χ κ β ℓ M u)
    (P : Tor M → Prop) [DecidablePred P] [Nonempty (Subtype (outside P))]
    (D : Mask M) (hd : distant R D) (he : exterior P D)
    (hj : Continuous (cutEnergy m n χ κ β ℓ P D)) :
    ∃ L : Field P →L[ℝ] ℝ,
      (∫⁻ x, ee (-(cutEnergy m n χ κ β ℓ P D x + L x))) ≤
        ee (count P * free m n χ κ β ℓ M +
          (10*A*crossing P n + 5000*count P/(M:ℝ)^2) * (factor c * H M)) := by
  have ht := torus_moments hc (M := M) (fun u v =>
    (mul_le_mul_of_nonneg_right (by linarith : c ≤ 2*c) (gradSq_nonneg v)).trans (hs u v))
    hK (fun u => (mul_nonneg (by positivity) (gradSq_nonneg u)).trans (h₀ u))
  refine dirichlet P hc hA hw ht hj ?_ ?_ ?_
  · intro x
    have h₁ := (deleted_le hn hA hd hw (extend P x)).trans
      (mul_le_mul_of_nonneg_right hr (gradSq_nonneg _))
    rw [cutEnergy]
    linarith only [h₀ (extend P x),h₁]
  · intro x y
    have h₁ := (deleted_second hn hA' hd hw' (extend P x) (extend P y)).trans
      (mul_le_mul_of_nonneg_right hr' (gradSq_nonneg _))
    simp only [cutEnergy,extend_add,extend_sub]
    linarith only [hs (extend P x) (extend P y),h₁]
  · intro x
    rw [cutEnergy]
    linarith only [deleted_face P he hA hw x]

/-- Every free set with a nonempty complement, including disconnected sets.
`D` may be empty, or may omit any directed crossing bonds outside `cut R`.
There is no error proportional to the number of sites in a hole. -/
theorem uniform_cut (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η₀ C : ℝ, 0 < κ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1/2 ∧ 0 < C ∧ ∃ R : ℕ,
      4 ≤ R ∧ ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] {κ β t : ℝ},
        0 < κ → κ ≤ κ₀ → 0 < β → t ∈ Icc (1-η₀) tp →
        ∀ (P : Tor M → Prop) [DecidablePred P] [Nonempty (Subtype (outside P))],
        ∀ D : Mask M, distant R D → exterior P D → ∃ L : Field P →L[ℝ] ℝ,
          (∫⁻ x, ee (-(cutEnergy m n χ κ β (ell m n t) P D x + L x))) ≤
            ee (count P * free m n χ κ β (ell m n t) M +
              C * (boundary P + count P / (M:ℝ)^2) * H M) := by
  obtain ⟨k₁,e₁,c₁,_,hk₁,hk',he₁,he',hc₁,-,h₁⟩ := torus_coercive hn hm hχ htp
  obtain ⟨k₂,e₂,c₂,_,hk₂,-,he₂,-,hc₂,-,h₂⟩ := torus_strong hn hm hχ htp
  have ha := ell_pos hn hm (show 0 < tp by linarith)
  obtain ⟨A,hA,hW⟩ := bond_upper hn hm hχ ha
  obtain ⟨k₃,A',hk₃,hA',hW'⟩ := uniform_second hn hm hχ ha
  let c := min c₁ c₂ / 2
  have hc : 0 < c := half_pos (lt_min hc₁ hc₂)
  have h₃ : 2*c ≤ c₁ := by unfold c; linarith [min_le_left c₁ c₂]
  have h₄ : 2*c ≤ c₂ := by unfold c; linarith [min_le_right c₁ c₂]
  obtain ⟨R,hR,hr,hr'⟩ := ((eventually_ge_atTop 4).and
    ((tail_small hn (2*A) hc).and (tail_small hn (2*A') hc))).exists
  have hw := weightSum_nonneg n
  have hf := factor_pos hc
  refine ⟨min k₁ (min k₂ k₃),min e₁ e₂,(10*A*weightSum n+5000)*factor c,
    lt_min hk₁ (lt_min hk₂ hk₃),lt_min he₁ he₂,(min_le_left _ _).trans he',
    by positivity,R,hR,?_⟩
  filter_upwards [h₁,h₂] with M hK hS
  intro inst κ β t hk hk₀ hb ht P dec pin D hd he
  obtain ⟨hk₁',h⟩ := le_min_iff.mp hk₀
  obtain ⟨hk₂',hk₃'⟩ := le_min_iff.mp h
  have ht₁ : t ∈ Icc (1-e₁) tp := ⟨(sub_le_sub_left (min_le_left _ _) _).trans ht.1,ht.2⟩
  have ht₂ : t ∈ Icc (1-e₂) tp := ⟨(sub_le_sub_left (min_le_right _ _) _).trans ht.1,ht.2⟩
  have hl := ell_lower hn hm (by linarith [ht₁.1]) ht.2
  have hk₈ := hk₁'.trans hk'
  obtain ⟨L,hL⟩ := remove_long hn hc hA.le hA'.le (R := R) hr hr' (hW hk hk₈ hb hl)
    (hW' hk hk₃' hb hl) (continuous_Kper m n hχ hk hk₈ hb (ha.trans_le hl) M)
    (fun u => (mul_le_mul_of_nonneg_right h₃ (gradSq_nonneg u)).trans (hK hk hk₁' hb ht₁ u).1)
    (fun u v => (mul_le_mul_of_nonneg_right h₄ (gradSq_nonneg v)).trans
      (hS hk hk₂' hb ht₂ u v).1) P D hd he
    (cut_continuous m n hχ hk hk₈ hb (ha.trans_le hl) P D)
  refine ⟨L,hL.trans (ee_mono (add_le_add le_rfl ?_))⟩
  have h₅ : 0 ≤ count P / (M:ℝ)^2 := by unfold count; positivity
  have h₆ : 0 ≤ boundary P := gradSq_nonneg _
  have h₇ := mul_le_mul_of_nonneg_left (crossing_le P hn) (show 0 ≤ 10*A by positivity)
  rw [← mul_assoc, mul_right_comm (10*A*weightSum n+5000) (factor c)]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (H_one M))
  apply mul_le_mul_of_nonneg_right _ hf.le
  rw [mul_div_assoc]
  linarith only [h₇,h₆,mul_nonneg (show 0 ≤ 10*A*weightSum n by positivity) h₅]

end LJ.Exp.Pinned
