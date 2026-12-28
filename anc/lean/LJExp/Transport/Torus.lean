import LJExp.Transport.Concentration
import LJExp.Statements

/-!
# A displacement difference on the reference torus

The translates of a difference sum to zero pointwise. Normalize the
opposite tilt by its average over translations. The resulting factor
is bounded by the number of sites, and has integral equal to that of
the original density. Thus we need no moments of the tilted measures.
-/

open MeasureTheory Set
noncomputable section
namespace LJ.Exp.Transport
open LJ

variable {I : Type} [AddCommGroup I]

def tr (i : I) (x : I → Plane) (j : I) := x (j+i)

lemma tr_cont (i : I) : Continuous (tr i) :=
  continuous_pi fun j => continuous_apply (j+i)

private def reindex (i : I) :=
  (MeasurableEquiv.piCongrLeft (fun _ : I => Plane) (Equiv.addRight i)).symm

private lemma reindex_apply (i : I) (x : I → Plane) : reindex i x = tr i x := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : I => Plane) (Equiv.addRight i)
  have hv (y : I → Plane) (j : I) : e y (j + i) = y j :=
    Equiv.piCongrLeft_apply_apply (P := fun _ : I => Plane) (Equiv.addRight i) y j
  ext j : 1
  have h := hv (e.symm x) j
  rw [e.apply_symm_apply] at h
  exact h.symm

variable [Fintype I]

private lemma reindex_mp (i : I) : MeasurePreserving (reindex i) :=
  (volume_measurePreserving_piCongrLeft (fun _ : I => Plane) (Equiv.addRight i)).symm _

theorem translate_tail {K u : (I → Plane) → ℝ} {c r : ℝ}
    (hK : Continuous K) (hu : Continuous u)
    (hZ : Integrable fun x => Real.exp (-K x))
    (hs : ∀ i x, K (tr i x) = K x) (hz : ∀ x, ∑ i, u (tr i x) = 0)
    (hc : 0 < c) (hr : 0 ≤ r)
    (hmid : ∀ x y, c * (u x - u y) ^ 2 ≤ K x + K y - 2 * K ((2 : ℝ)⁻¹ • (x + y))) :
    ∫ x in {x | r ≤ u x}, Real.exp (-K x) ≤
      Real.exp (-c * r ^ 2) * ∫ x, Real.exp (-K x) := by
  refine tail_of_tilt hK hu hZ (fun t => ?_) hc hr hmid
  let N : ℝ := Fintype.card I
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let p := fun x => Real.exp (-K x)
  let w := fun x => Real.exp (-t * u x)
  let A := fun x => ∑ i : I, w (tr i x)
  have hw : Continuous w := Real.continuous_exp.comp (continuous_const.mul hu)
  have hA : Continuous A := continuous_finsetSum _ fun i _ => hw.comp (tr_cont i)
  have hle (x) : N ≤ A x := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Real.add_one_le_exp (-t * u (tr i x))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, zero_add, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one] at h
    exact h
  have ha (x) := hN.trans_le (hle x)
  have htr (i : I) (x) : A (tr i x) = A x := by
    have he (j : I) : tr j (tr i x) = tr (j+i) x := by ext k : 1; simp [tr, add_assoc]
    unfold A
    simp_rw [he]
    exact Equiv.sum_comp (Equiv.addRight i) (fun j => w (tr j x))
  let G := fun x => N * w x / A x * p x
  have hg : Continuous G := ((continuous_const.mul hw).div hA (fun x => (ha x).ne')).mul
    (Real.continuous_exp.comp hK.neg)
  have hg' : Integrable G := by
    refine (hZ.const_mul N).mono' hg.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h1 : w x ≤ A x := by
      have h2 : tr (0 : I) x = x := by ext j : 1; simp [tr]
      have h3 := Finset.single_le_sum (f := fun i => w (tr i x))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ (0 : I))
      rw [h2] at h3
      exact h3
    have h2 : N * w x / A x ≤ N := (div_le_iff₀ (ha x)).mpr
      (mul_le_mul_of_nonneg_left h1 hN.le)
    have h3 : 0 ≤ G x := mul_nonneg
      (div_nonneg (mul_nonneg hN.le (Real.exp_pos _).le) (ha x).le) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg h3]
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  refine ⟨G, hg', fun x => ?_, ?_⟩
  · rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (ha x)).mpr
      (by rw [mul_comm (w x)]; exact mul_le_mul_of_nonneg_right (hle x) (Real.exp_pos _).le))
      (Real.exp_pos _).le
  · have hsum (x) : ∑ i : I, G (reindex i x) = N * p x := by
      simp only [G, reindex_apply, htr, p, hs]
      rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]
      exact congrArg (· * p x) (mul_div_cancel_right₀ N (ha x).ne')
    have h1 := integral_finsetSum (μ := volume) Finset.univ
      (f := fun i x => G (reindex i x)) (fun i _ => (reindex_mp i).integrable_comp_of_integrable hg')
    simp only [hsum, integral_const_mul, fun i => (reindex_mp i).integral_comp' G,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    exact (le_of_mul_le_mul_left h1.le hN)

abbrev Torus (M : ℕ) := ZMod M × ZMod M

/-- The Hamiltonian used in `fB`, with mass `h`. -/
def torusK (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ h : ℝ) {M : ℕ} [NeZero M]
    (x : Torus M → Plane) :=
  Kper m n χ κ β ℓ M x + h ^ 2 * (∑ j, ‖x j‖ ^ 2) / 2

lemma torusK_tr (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ h : ℝ) {M : ℕ} [NeZero M]
    (i : Torus M) (x : Torus M → Plane) :
    torusK m n χ κ β ℓ h (tr i x) = torusK m n χ κ β ℓ h x := by
  unfold torusK Kper
  apply congrArg₂ (· + ·)
  · apply congrArg ((1 / 2 : ℝ) * ·)
    refine Fintype.sum_equiv (Equiv.addRight i) _ _ ?_
    intro j
    refine tsum_congr fun v => ?_
    simp only [tr, Equiv.coe_addRight]
    rw [add_right_comm j _ i]
  · apply congrArg (fun s : ℝ => h ^ 2 * s / 2)
    exact Equiv.sum_comp (Equiv.addRight i) (fun j => ‖x j‖ ^ 2)

theorem bond_tail {m n κ β ℓ h c r : ℝ} {χ : ℝ → ℝ} {M : ℕ} [NeZero M]
    (i j : Torus M) (p : Plane →L[ℝ] ℝ)
    (hK : Continuous (torusK m n χ κ β ℓ h (M := M)))
    (hZ : Integrable fun x : Torus M → Plane => Real.exp (-torusK m n χ κ β ℓ h x))
    (hc : 0 < c) (hr : 0 ≤ r)
    (hmid : ∀ x y : Torus M → Plane, c * (p (x j - x i) - p (y j - y i)) ^ 2 ≤
      torusK m n χ κ β ℓ h x + torusK m n χ κ β ℓ h y -
      2 * torusK m n χ κ β ℓ h ((2 : ℝ)⁻¹ • (x + y))) :
    ∫ x in {x : Torus M → Plane | r ≤ p (x j - x i)}, Real.exp (-torusK m n χ κ β ℓ h x) ≤
      Real.exp (-c * r ^ 2) * ∫ x : Torus M → Plane, Real.exp (-torusK m n χ κ β ℓ h x) := by
  refine translate_tail (u := fun x => p (x j - x i)) hK
    (p.continuous.comp ((continuous_apply j).sub (continuous_apply i))) hZ
    (torusK_tr _ _ _ _ _ _ _) ?_ hc hr hmid
  intro x
  simp only [tr, map_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr ((Equiv.sum_comp (Equiv.addLeft j) (fun k => p (x k))).trans
    (Equiv.sum_comp (Equiv.addLeft i) (fun k => p (x k))).symm)

end LJ.Exp.Transport
