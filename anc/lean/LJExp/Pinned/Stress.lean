import LJExp.Pinned.Perturb
import LJExp.Transport.Restriction

/-! # Cancellation of the bulk linear stress for a single lattice frame

The bond response can be an arbitrary function of the displacement difference.
After averaging translations, its linear pairing with a periodic gradient
sums to zero. No integrability of the response in isolation is needed.
-/

open MeasureTheory Filter Finset
noncomputable section
namespace LJ.Exp.Pinned
open LJ Vibration Transport

variable {M : ℕ} [NeZero M] {m n κ β ℓ B c A : ℝ} {χ : ℝ → ℝ}

def stress (L : NZ → Plane → Plane →ₗ[ℝ] ℝ) (p u : Tor M → Plane) :=
  ∑ v ∈ cut M, ∑ i, L v (diff u v.1 i) (diff p v.1 i)

lemma stress_cancel (L : NZ → Plane → Plane →ₗ[ℝ] ℝ) (p u : Tor M → Plane) :
    ∑ t, stress L p (tr t u) = 0 := by
  unfold stress
  rw [sum_comm]
  refine sum_eq_zero fun v _ => ?_
  rw [sum_comm]
  have e (i : Tor M) : ∑ t, L v (diff (tr t u) v.1 i) (diff p v.1 i) =
      ∑ t, L v (diff u v.1 t) (diff p v.1 i) := by
    refine Fintype.sum_equiv (Equiv.addLeft i) _ _ fun t => ?_
    simp only [Equiv.coe_addLeft,diff,tr,add_right_comm i (offset M v.1)]
  simp only [e]
  rw [sum_comm]
  refine sum_eq_zero fun t _ => ?_
  have h : ∑ i, diff p v.1 i = 0 := by
    unfold diff
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (offset M v.1)) p)
  rw [← map_sum,h,map_zero]

private lemma shift_density {T : (Tor M → Plane) → ℝ}
    (t : Tor M) (he : ∀ x, T (tr t x) = T x) :
    MeasurePreserving (tr t) (density T) (density T) := by
  let a := MeasurableEquiv.piCongrLeft (fun _ : Tor M => Plane) (Equiv.addRight t)
  have ha : MeasurePreserving a.symm :=
    (volume_measurePreserving_piCongrLeft (fun _ => Plane) (Equiv.addRight t)).symm _
  have e : tr t = ⇑a.symm := by
    funext x i
    have e₁ : a (a.symm x) (i+t) = a.symm x i :=
      Equiv.piCongrLeft_apply_apply (P := fun _ => Plane) (Equiv.addRight t) (a.symm x) i
    rw [a.apply_symm_apply] at e₁
    exact e₁
  refine ⟨(tr_cont t).measurable,?_⟩
  ext s hs
  rw [Measure.map_apply (tr_cont t).measurable hs,density,withDensity_apply _ ((tr_cont t).measurable hs),
    withDensity_apply _ hs,← ha.setLIntegral_comp_preimage_emb a.symm.measurableEmbedding _ s]
  simp only [← e,he]

lemma shift_mean {T g : (Tor M → Plane) → ℝ}
    (he : ∀ t x, T (tr t x) = T x) (hi : Integrable g (density T))
    (hs : ∀ u, 0 ≤ ∑ t, g (tr t u)) : 0 ≤ ∫ u, g u ∂density T := by
  have h (t) := shift_density t (he t)
  have hm (t) : MeasurableEmbedding (tr t (I := Tor M)) := by
    exact (tr_cont t).measurable.measurableEmbedding
      (fun x y h => funext fun i => by
        simpa [tr] using congrFun h (i-t))
  have h₁ : 0 ≤ ∫ u, ∑ t, g (tr t u) ∂density T := integral_nonneg hs
  rw [integral_finsetSum _ (f := fun t u => g (tr t u))
    (fun t _ => (h t).integrable_comp_of_integrable hi)] at h₁
  have e (t) : ∫ u, g (tr t u) ∂density T = ∫ u, g u ∂density T :=
    (h t).integral_comp (hm t) g
  simp only [e,sum_const,card_univ,nsmul_eq_mul] at h₁
  exact nonneg_of_mul_nonneg_right h₁ (by positivity)

theorem stress_lower
    (h : Moments (Vibration.energy m n χ κ β ℓ M) B)
    {Δ : (Tor M → Plane) → ℝ} (hi : Integrable Δ (density (Vibration.energy m n χ κ β ℓ M)))
    (L : NZ → Plane → Plane →ₗ[ℝ] ℝ) (p : Tor M → Plane) (σ : NZ → Tor M → ℝ)
    (hs : ∀ u, stress L p u ≤ Δ u + penalty n σ u) :
    -(squareCost n σ * (2*B)) ≤ average (Vibration.energy m n χ κ β ℓ M) Δ := by
  let T := Vibration.energy m n χ κ β ℓ M
  have he (t u) : T (tr t u) = T u := by
    have e : T = torusK m n χ κ β ℓ (100/M) (M := M) := by
      funext x; unfold T; rw [Vibration.energy,mass_eq]; rfl
    rw [e,torusK_tr]
  obtain ⟨hp,hp'⟩ := penalty_mean h n σ
  have h₁ := shift_mean he (hi.fun_add hp) (fun u =>
    (stress_cancel L p u).ge.trans (sum_le_sum fun t _ => hs (tr t u)))
  rw [integral_add hi hp] at h₁
  rw [average,le_div_iff₀ h.pos]
  linarith only [h₁,hp']

/-- The signed term in `perturbed_cut` is absorbed if the bulk first
variation is the pairing with a periodic gradient up to a quadratic error.
The two coefficient families may be different. -/
theorem stress_cut (P : Tor M → Prop) [DecidablePred P] [Nonempty (Subtype (outside P))]
    (hn : 2 < n) (hc : 0 < c) (hA : 0 ≤ A) (hw : BondBound m n χ κ β ℓ A)
    (hs : ∀ u v : Tor M → Plane, c * gradSq v ≤
      Kper m n χ κ β ℓ M (u+v) + Kper m n χ κ β ℓ M (u-v) - 2 * Kper m n χ κ β ℓ M u)
    (hT : Moments (Vibration.energy m n χ κ β ℓ M) (momentConst (coeff c M)))
    {J δ : Field P → ℝ} (hj : Continuous J) (hδ : Continuous δ)
    (h₀ : ∀ x, c * gradSq (extend P x) ≤ J x)
    (h₁ : ∀ x y, c * gradSq (extend P y) ≤ J (x+y) + J (x-y) - 2 * J x)
    (herr : ∀ x, Kper m n χ κ β ℓ M (extend P x) + δ x ≤ J x + face P n A x)
    (σ τ : NZ → Tor M → ℝ)
    (hi : Integrable (δ ∘ take P 0) (density (Vibration.energy m n χ κ β ℓ M)))
    (hosc : ∀ x y, δ (take P 0 y) - δ (take P 0 x) ≤
      c/8 * gradSq (x-y) + pairTerm n σ y (x-y))
    (L : NZ → Plane → Plane →ₗ[ℝ] ℝ) (p : Tor M → Plane)
    (hlin : ∀ u, stress L p u ≤ δ (take P 0 u) + penalty n τ u) :
    ∃ b : Field P →L[ℝ] ℝ,
      (∫⁻ x, ee (-(J x + b x))) ≤ ee (count P * free m n χ κ β ℓ M +
        (10*A*crossing P n + 5000*count P/(M:ℝ)^2 +
          2*(stepSize n c)⁻¹ * squareCost n σ + 2*squareCost n τ) * (factor c * H M)) := by
  obtain ⟨b,hb⟩ := perturbed_cut P hn hc hA hw hs hT hj hδ h₀ h₁ herr σ hi hosc
  have h := stress_lower hT hi L p τ hlin
  rw [moment_eq] at h
  exact ⟨b,hb.trans (ee_mono (by linarith only [h]))⟩

end LJ.Exp.Pinned
