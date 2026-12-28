import LJExp.Transport.Approximation

/-! # Unwrapping a torus into a finite labelled crystal

Small increments, with no absolute displacement restriction, suffice to recognise
the labels. A relabelling that preserves small increments preserves every oriented
basis step. Its difference from the identity is constant and hence zero.
-/

open Set

namespace LJ.Exp.Trial

open LJ LJ.Low LJ.Exp.Vibration LJ.Exp.Transport

noncomputable section

variable {M : ℕ} [NeZero M] {β ℓ r : ℝ} {u : Tor M → Plane}

def site (i : Tor M) : Site := (i.1.val, i.2.val)

def ref (ℓ : ℝ) (i : Tor M) := triPoint ℓ (site i)

def move (β ℓ : ℝ) (u : Tor M → Plane) := ref ℓ + (√β)⁻¹ • u

lemma off_site (i : Tor M) : offset M (site i) = i := by simp [offset, site]

lemma site_injective : Function.Injective (site (M := M)) :=
  Function.LeftInverse.injective (off_site (M := M))

omit [NeZero M] in
lemma offset_sub (v w : Site) : offset M (v - w) = offset M v - offset M w := by
  ext <;> simp [offset]

lemma shift_site (i j : Tor M) : i + offset M (site j - site i) = j := by
  rw [offset_sub, off_site, off_site, add_sub_cancel]

lemma move_sub (β ℓ : ℝ) (u : Tor M → Plane) (i j : Tor M) :
    move β ℓ u j - move β ℓ u i = triPoint ℓ (site j - site i) +
      (√β)⁻¹ • diff u (site j - site i) i := by
  rw [diff, shift_site, smul_sub, triPoint_sub']
  simp only [move, ref, Pi.add_apply, Pi.smul_apply]
  abel

lemma move_injective (hr : 0 < r) (hr' : r ≤ 1 / 4) (hb : 0 < β) (hl : 0 < ℓ)
    (hu : u ∈ goodSet M (r * √β * ℓ / 2)) : Function.Injective (move β ℓ u) := by
  intro i j he
  by_contra h
  have hs := (separation hr hb hl hu (site i - site j) j).1
  rw [← move_sub, he, sub_self, norm_zero] at hs
  have hn := norm_triPoint_pos hl (sub_ne_zero.mpr (site_injective.ne h))
  exact not_lt.mpr hs (mul_pos (by linarith) (hl.trans_le hn))

lemma relative_move (hr : 0 < r) (hb : 0 < β) (hl : 0 < ℓ)
    (hu : u ∈ goodSet M (r * √β * ℓ / 2)) (i j : Tor M) :
    ‖move β ℓ u j - move β ℓ u i - (ref ℓ j - ref ℓ i)‖ ≤ r * ‖ref ℓ j - ref ℓ i‖ := by
  rw [move_sub, ref, ref, ← triPoint_sub', add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (Real.sqrt_pos.mpr hb)]
  refine (long_bond hu (by positivity) i _).trans_eq ?_
  rw [norm_triPoint hl.le, norm_triPoint zero_le_one]
  ring

lemma step_rigid (hr' : r ≤ 1 / 4) (hl : 0 < ℓ) {p q : Site}
    (hp : ‖triPoint ℓ p‖ = ℓ) (x : Plane)
    (hx : ‖x - triPoint ℓ p‖ ≤ r * ‖triPoint ℓ p‖)
    (hy : ‖x - triPoint ℓ q‖ ≤ r * ‖triPoint ℓ q‖) : q = p := by
  by_contra h
  have h₁ := norm_triPoint_pos hl (sub_ne_zero.mpr h)
  rw [triPoint_sub'] at h₁
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (triPoint ℓ q) x (triPoint ℓ p)
  rw [norm_sub_rev (triPoint ℓ q) x] at h₂
  have h₃ := norm_sub_norm_le (triPoint ℓ q) (triPoint ℓ p)
  have h₄ := mul_le_mul_of_nonneg_right hr' (norm_nonneg (triPoint ℓ q))
  have h₅ := mul_le_mul_of_nonneg_right hr' (norm_nonneg (triPoint ℓ p))
  linarith

private lemma connected {f : Tor M → Plane} (hl : 0 < ℓ)
    (h : ∀ i j, ‖triPoint ℓ (site j - site i)‖ = ℓ → f i = f j) (i : Tor M) :
    f i = f 0 := by
  have e (a b : ℕ) (ha : a < M) (hb : b < M) :
      site ((a : ZMod M), (b : ZMod M)) = ((a : ℤ), (b : ℤ)) := by
    rw [site, ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb]
  have en (p : Site) (hp : p = (1,0) ∨ p = (0,1)) : ‖triPoint ℓ p‖ = ℓ := by
    refine (pow_left_inj₀ (norm_nonneg _) hl.le two_ne_zero).mp ?_
    rw [norm_triPoint_sq, hexNat_cast]; rcases hp with rfl | rfl <;> norm_num
  have row (a b : ℕ) (ha : a < M) (hb : b < M) : f (a,b) = f (a,0) := by
    induction b with
    | zero => simp
    | succ b ih =>
      refine Eq.trans (h ((a : ZMod M),(b : ZMod M)) _ ?_).symm (ih (by omega))
      rw [e _ _ ha hb, e _ _ ha (by omega)]
      exact en _ (Or.inr (by ext <;> simp))
  have col (a : ℕ) (ha : a < M) : f (a,0) = f 0 := by
    induction a with
    | zero => rw [Nat.cast_zero]; rfl
    | succ a ih =>
      refine Eq.trans (h ((a : ZMod M),0) _ ?_).symm (ih (by omega))
      rw [site, site, ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt (by omega : a < M)]
      exact en _ (Or.inl (by ext <;> simp))
  simpa using (row i.1.val i.2.val i.1.val_lt i.2.val_lt).trans (col i.1.val i.1.val_lt)

/-- The `N!` relabelled copies of the trial region are pairwise disjoint. -/
theorem unique_labels (hr : 0 < r) (hr' : r ≤ 1 / 4) (hb : 0 < β) (hl : 0 < ℓ)
    {v : Tor M → Plane} (hu : u ∈ goodSet M (r * √β * ℓ / 2))
    (hv : v ∈ goodSet M (r * √β * ℓ / 2)) (σ : Equiv.Perm (Tor M))
    (he : ∀ i, move β ℓ u i = move β ℓ v (σ i)) : ∀ i, σ i = i := by
  let f := fun i => ref ℓ (σ i) - ref ℓ i
  have h (i j : Tor M) (hij : ‖triPoint ℓ (site j - site i)‖ = ℓ) : f i = f j := by
    have hx := relative_move hr hb hl hu i j
    have hy := relative_move hr hb hl hv (σ i) (σ j)
    rw [← he, ← he] at hy
    simp only [ref, ← triPoint_sub'] at hx hy
    have hs := step_rigid hr' hl hij _ hx hy
    have h₁ := congrArg (triPoint ℓ) hs
    rw [triPoint_sub', triPoint_sub'] at h₁
    unfold f ref
    rw [sub_eq_iff_eq_add.mp h₁]; abel
  have h₁ : ∑ i, f i = 0 := by
    unfold f
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (ref ℓ), sub_self]
  simp_rw [connected hl h] at h₁
  rw [Finset.sum_const, Finset.card_univ] at h₁
  rw [← Nat.cast_smul_eq_nsmul ℝ] at h₁
  have h₀ := (smul_eq_zero.mp h₁).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
  intro i
  exact site_injective (Low.triPoint_injective hl (sub_eq_zero.mp ((connected hl h i).trans h₀)))

end
end LJ.Exp.Trial
