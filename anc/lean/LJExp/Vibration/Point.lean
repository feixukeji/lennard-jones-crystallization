import LJExp.Vibration.Strong

/-!
# A point evaluation bound for the massive torus

Average over a square of side `⌈M^(2/3)⌉` and use the two coordinate paths.
The resulting `M^(2/3)` bound is weaker than the sharp logarithm, but still
sublinear in the period, which suffices for the limit of the free energy.
-/

namespace LJ.Exp.Vibration
open LJ LJ.Low

variable {M : ℕ} [NeZero M]

noncomputable def massSq (u : Tor M → Plane) : ℝ := ∑ i, ‖u i‖ ^ 2

lemma massSq_nonneg (u : Tor M → Plane) : 0 ≤ massSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma sum_inj {ι ν : Type} [Fintype ν] (s : Finset ι) (f : ι → ν)
    (hf : Set.InjOn f s) (g : ν → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∑ i ∈ s, g (f i) ≤ ∑ j, g j := by
  classical
  rw [← Finset.sum_image hf]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hg j

private lemma axis (u : Tor M → Plane) (i : Tor M) (a : Site) (r : ℕ)
    (hinj : Set.InjOn (fun j : ℕ => i + j • offset M a) (Finset.range r)) :
    ‖u (i + r • offset M a) - u i‖ ^ 2 ≤ r * ∑ j, ‖diff u a j‖ ^ 2 := by
  let f := fun j : ℕ => i + j • offset M a
  have he : u (i + r • offset M a) - u i = ∑ j ∈ Finset.range r, diff u a (f j) := by
    have h := Finset.sum_range_sub (fun j => u (f j)) r
    simpa only [diff, f, succ_nsmul, ← add_assoc, zero_smul, add_zero] using h.symm
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_le_card_mul_sum_sq.trans ?_)
  rw [Finset.card_range]
  exact mul_le_mul_of_nonneg_left (sum_inj _ f hinj (fun j => ‖diff u a j‖ ^ 2)
    (fun _ => sq_nonneg _)) (Nat.cast_nonneg _)

omit [NeZero M] in
private lemma cast_inj {r : ℕ} (hr : r ≤ M) :
    Set.InjOn (fun j : ℕ => (j : ZMod M)) (Finset.range r) := by
  intro j hj k hk h
  have h₁ : j < M := (Finset.mem_range.mp hj).trans_le hr
  have h₂ : k < M := (Finset.mem_range.mp hk).trans_le hr
  simpa only [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂] using congrArg ZMod.val h

lemma norm_sq_sum_le (x y : Plane) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans
    (by nlinarith [sq_nonneg (‖x‖ - ‖y‖)])

lemma norm_sq_sub_le (x y : Plane) : ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_sq_sum_le x (-y)

private lemma path (u : Tor M → Plane) (i : Tor M) (r : ℕ) (hr : r ≤ M)
    (a b : ℕ) (ha : a ≤ r) (hb : b ≤ r) :
    ‖u (i + ((a : ZMod M), (b : ZMod M))) - u i‖ ^ 2 ≤ 2 * r * gradSq u := by
  have e₁ (j : ℕ) : j • offset M (1,0) = ((j : ZMod M), 0) := by
    ext <;> simp [offset, nsmul_eq_mul]
  have e₂ (j : ℕ) : j • offset M (0,1) = (0, (j : ZMod M)) := by
    ext <;> simp [offset, nsmul_eq_mul]
  let w := i + ((a : ZMod M), 0)
  have h₁ := axis u i (1,0) a (by
    intro j hj k hk he
    rw [add_right_inj, e₁, e₁] at he
    exact cast_inj (ha.trans hr) hj hk (congrArg Prod.fst he))
  have h₂ := axis u w (0,1) b (by
    intro j hj k hk he
    rw [add_right_inj, e₂, e₂] at he
    exact cast_inj (hb.trans hr) hj hk (congrArg Prod.snd he))
  rw [e₁] at h₁
  rw [e₂, show w + (0, (b : ZMod M)) = i + ((a : ZMod M), (b : ZMod M)) by
    unfold w; rw [add_assoc]; simp] at h₂
  have h₃ := norm_sq_sum_le (u (i + ((a : ZMod M), (b : ZMod M))) - u w) (u w - u i)
  rw [sub_add_sub_cancel] at h₃
  have h₄ := h₁.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (by positivity))
  have h₅ := h₂.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity))
  unfold gradSq
  linarith only [h₃, h₄, h₅]

lemma point_average (u : Tor M → Plane) (i : Tor M) (r : ℕ) (hr : r ≤ M) :
    (r : ℝ) ^ 2 * ‖u i‖ ^ 2 ≤ 2 * massSq u + 4 * (r : ℝ) ^ 2 * r * gradSq u := by
  let B := Finset.range r ×ˢ Finset.range r
  let j := fun p : ℕ × ℕ => i + ((p.1 : ZMod M), (p.2 : ZMod M))
  have hinj : Set.InjOn j B := by
    intro p hp q hq he
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq
    have e := add_left_cancel he
    exact Prod.ext (cast_inj hr hp₁ hq₁ (congrArg Prod.fst e))
      (cast_inj hr hp₂ hq₂ (congrArg Prod.snd e))
  have hm : ∑ p ∈ B, ‖u (j p)‖ ^ 2 ≤ massSq u :=
    sum_inj B j hinj (fun x => ‖u x‖ ^ 2) fun _ => sq_nonneg _
  have h (p) (hp : p ∈ B) : ‖u i‖ ^ 2 ≤ 2 * ‖u (j p)‖ ^ 2 + 4 * r * gradSq u := by
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    have h₁ : ‖u (j p) - u i‖ ^ 2 ≤ 2 * r * gradSq u :=
      path u i r hr _ _ (Finset.mem_range.mp hp₁).le (Finset.mem_range.mp hp₂).le
    have h₂ := norm_sq_sub_le (u (j p)) (u (j p) - u i)
    rw [sub_sub_cancel] at h₂
    linarith
  have hs := Finset.sum_le_sum h
  have e : B.card = r * r := by simp [B]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const,
    e, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul] at hs
  linarith only [hm, hs]

/-- Diagonal bound for the inverse massive gradient form, with no zero-mode exception. -/
theorem point_dual (u : Tor M → Plane) (i : Tor M) :
    ‖u i‖ ^ 2 ≤ 8 * (M : ℝ) ^ (2 / 3 : ℝ) *
      (gradSq u + massSq u / (M : ℝ) ^ 2) := by
  have hM : 1 ≤ (M : ℝ) := by exact_mod_cast NeZero.one_le
  have hM' : 0 < (M : ℝ) := by linarith
  let a := (M : ℝ) ^ (2 / 3 : ℝ)
  have ha : 1 ≤ a := Real.one_le_rpow hM (by norm_num)
  have ha' : 0 < a := by linarith
  have h₁ : a ≤ M := by
    conv_rhs => rw [← Real.rpow_one (M : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  have h₂ : a ^ 2 * a = (M : ℝ) ^ 2 := by
    rw [← pow_succ]
    unfold a
    rw [← Real.rpow_mul_natCast hM'.le, show (2 / 3 : ℝ) * ((2 + 1 : ℕ) : ℝ) = 2 by norm_num,
      Real.rpow_two]
  let r := ⌈a⌉₊
  have h₃ : a ≤ (r : ℝ) := Nat.le_ceil _
  have h₄ : (r : ℝ) ≤ 2 * a := by linarith [show (r : ℝ) < a + 1 from Nat.ceil_lt_add_one ha'.le]
  have h₅ := point_average u i r (Nat.ceil_le.mpr h₁)
  have hm := massSq_nonneg u
  have hg := gradSq_nonneg u
  have h₆ : massSq u ≤ (r : ℝ) ^ 2 * a * (massSq u / (M : ℝ) ^ 2) := by
    calc massSq u = (a ^ 2 * a) * (massSq u / (M : ℝ) ^ 2) := by
            rw [h₂, mul_div_cancel₀ _ (by positivity)]
         _ ≤ _ := by gcongr
  have h₇ := mul_le_mul_of_nonneg_right h₄ (show 0 ≤ (r : ℝ) ^ 2 * gradSq u by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (r : ℝ) ^ 2 by positivity)
  change _ ≤ (r : ℝ) ^ 2 * (8 * a * _)
  linarith only [h₅, h₆, h₇, hm]

end LJ.Exp.Vibration
