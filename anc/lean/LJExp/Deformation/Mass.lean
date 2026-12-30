import LJExp.Deformation.Actual

/-! # Mass interpolation and local couplings for the actual physical graph

The lower endpoint is the mass in the definition of `fB`. The cost of
removing it uses the centred, massless law of the retained variables.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Deformation
open LJ Dictionary Vibration Pinned LJ.Exp.Euclidean

variable {m n tp κ β t L : ℝ} {χ : ℝ → ℝ} {N M : ℕ}
  {f : Fiber N} {p : Geometry} {d : Box} {z : f.Space}

def difference (e : Fin M ≃ f.Survivors d p z) (χ : ℝ → ℝ) (κ : ℝ) (j : ℕ) (u : ℝ) :=
  Euclidean.trace (lifted e χ κ) u - f.l/(period j : ℝ)^2 *
    Euclidean.trace (Kper d.m d.n χ κ d.β d.ℓ (period j)) u

def integrated (e : Fin M ≃ f.Survivors d p z) (χ : ℝ → ℝ) (κ : ℝ) (j : ℕ) :=
  limUnder atTop fun t : ℝ => ∫ u in (mass (period j)/2)..t, difference e χ κ j u

lemma centred_mass {I : Type} [Fintype I] {K : (I → Plane) → ℝ}
    {B : (I → Plane) →L[ℝ] ℝ} {s b D : ℝ} (hc : Continuous K)
    (hk : ∀ x, 0 ≤ K x) (hs : ∀ x y, 0 ≤ K (x+y)+K (x-y)-2*K x)
    (hb : 0 < b) (h : ∀ x, b*(∑ i, ‖x i‖^2) ≤ K x)
    (hB : minimum K B) (hm : Moments (fun x => K x+B x) D) (hp : 0 < s) :
    (∫⁻ x, ee (-(K x+B x))) ≤ ee (value K s + D*s*Fintype.card I) := by
  have h₁ := (Mean.sum Finset.univ hm.site).mul hp.le
  have h₂ := hB.compare hc hb h hm (h₁.mono (le_of_eq
    (show s * (∑ _ : I, D * part (fun x => K x+B x)) =
        D*s*Fintype.card I * part (fun x => K x+B x) by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring)))
    (massive K s) (fun _ => le_rfl) (best K s)
  have he := (potential_moments hc hk hs hp).integral
  change (∫⁻ x, ee (-(K x+B x))) ≤ ee _ * ∫⁻ x, ee (-potential K s x) at h₂
  rw [he,ee,ee,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add] at h₂
  exact h₂.trans_eq (by unfold value ee; rw [add_comm (Real.log _)])

set_option maxHeartbeats 900000 in
theorem kept_mass (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k c : ℝ, 0 < k ∧ 0 < c ∧ ∀ κ, 0 < κ → κ ≤ k →
      ∃ R q : ℝ, 10 ≤ R ∧ 0 < q ∧ q ≤ 1/50 ∧
      ∀ p : Geometry, R ≤ p.r → p.q ≤ q → ∀ᶠ j : ℕ in atTop,
      ∀ {β t L : ℝ}, 0 < β → t ∈ Ioo 1 tp → 1 ≤ L →
      ∀ {N M : ℕ} {f : Fiber N} {z : f.Space},
      let d := canonical m n β t L
      f.Facts d p → z ∈ f.sites d p → ∀ e : Fin M ≃ f.Survivors d p z,
        let J := lifted e χ κ
        let F := Kper m n χ κ β d.ℓ (period j)
        let s := mass (period j)/2
        let D := variance c (logScale (4*L/d.ℓ))
        (Tendsto (fun b : ℝ => ∫ u in s..b, difference e χ κ j u) atTop
          (𝓝 (value J s - f.l * fB m n χ κ β j d.ℓ))) ∧
        (∃ B, minimum J B ∧ f.keptTilt d p χ κ (Subtype.val ∘ e) B ≤
          ee (f.l*fB m n χ κ β j d.ℓ + integrated e χ κ j + D*s*f.l)) ∧
        ∀ u : ℝ, 0 < u →
          SmoothEnergy (Euclidean.lift (potential J u)) ∧
          ∀ {S : Type} [Fintype S] (a : Chart S f.I) (b : Chart S (Tor (period j))),
            ∃ μ, Coupled (prob (potential J u)) (prob (massive F u)) μ ∧ IsProbabilityMeasure μ ∧
              ∀ v, Integrable (Euclidean.test a b (potential J u) (massive F u) v) μ ∧
                (∫ x, Euclidean.test a b (potential J u) (massive F u) v x ∂μ) = 0 := by
  obtain ⟨k,c,C,hk,hk',hc,hC,h⟩ := kept_gap hn hm hχ htp
  obtain ⟨k',η,c',C',hk₀,hη,_,hc',hC',hT⟩ := torus_laws hn hm hχ htp
  refine ⟨min k k',c,lt_min hk hk₀,hc,?_⟩
  intro κ hκ hκ'
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hκ'
  obtain ⟨R,q,hR,hq,hq',h₃⟩ := h κ hκ h₁
  refine ⟨R,q,hR,hq,hq',?_⟩
  intro p hr hp
  filter_upwards [period_tendsto.eventually hT] with j hj
  intro β t L hb ht hL N M f z d hf hz e J F s D
  obtain ⟨sm,hg⟩ := h₃ p hr hp hb ht hL hf hz e
  have reg := canonical_regime hn hm hb ht.1 hL
  have hl : 0 < d.ℓ := reg.spacing
  obtain ⟨he,hF,ht',htor⟩ := hj hκ h₂ hb (r := t)
    (show t ∈ Icc (1-η) tp from ⟨by linarith [ht.1],ht.2.le⟩)
  have hs : 0 < s := half_pos (mass_pos _)
  have hj₀ (w) : 0 ≤ J w := (mul_nonneg hc.le (shortSq_nn _ _)).trans (hg 0 w).1
  have hj₁ (x w) : 0 ≤ J (x+w) + J (x-w) - 2*J x :=
    (mul_nonneg hc.le (shortSq_nn _ _)).trans (hg x w).2.2.1
  have hj₂ (w) : J w ≤ C*(4*M^2)*squares w :=
    (hg 0 w).2.1.trans ((mul_le_mul_of_nonneg_left (short_field e w) hC.le).trans_eq
      (mul_assoc ..).symm)
  have hfc := continuous_Kper m n hχ hκ (h₁.trans hk') hb hl (period j)
  have hfs (x y) := (mul_nonneg hc'.le (gradSq_nonneg y)).trans (ht' x y)
  let ρ := f.l/(period j:ℝ)^2
  have heρ : ρ*Fintype.card (Tor (period j)) = Fintype.card f.I := by
    rw [card_tor,Nat.cast_pow]
    exact div_mul_cancel₀ _ (by have := NeZero.pos (period j); positivity)
  have hv := mass_identity sm.continuous hj₀ hj₂ (by positivity) hj₁ hfc
    (fun x => (hF x).1) (fun x => (hF x).2) hC'.le hfs hs ρ heρ
  have eq : ρ*value F s = f.l*fB m n χ κ β j d.ℓ := by
    rw [fB_eq,show Vibration.free m n χ κ β d.ℓ (100 * (j+1)) =
      value F s/(period j:ℝ)^2 from he.symm]
    unfold ρ; ring
  change Tendsto (fun b : ℝ => ∫ u in s..b, difference e χ κ j u) atTop
    (𝓝 (value J s-ρ*value F s)) at hv
  rw [eq] at hv
  refine ⟨hv,?_,fun u hu => ?_⟩
  · obtain ⟨B,hB,hM,_⟩ := lifted_observations reg hf hz e hχ hκ
      (h₁.trans hk') hc (fun x w => ⟨(hg x w).1,(hg x w).2.2.1⟩)
    have hD := logScale_pos (d := 4*L/d.ℓ) (by positivity)
    obtain ⟨b,hb',hbase⟩ := point_minorant hc hD (fun w => (hg 0 w).1) (kept_point reg hf hz e)
    have h₄ : integrated e χ κ j = value J s - f.l*fB m n χ κ β j d.ℓ := hv.limUnder_eq
    rw [h₄,add_sub_cancel]
    exact ⟨B,hB,centred_mass sm.continuous hj₀ hj₁ hb' hbase hB hM hs⟩
  · have sm' : SmoothEnergy (Euclidean.lift (potential J u)) :=
      smooth_potential (C := C*(4*M^2)) sm hu (fun x w => ⟨hj₁ x w,
        (hg x w).2.2.2.trans ((mul_le_mul_of_nonneg_left (short_field e w) hC.le).trans_eq
          (mul_assoc ..).symm)⟩)
    obtain ⟨_,smF,hM⟩ := htor u hu
    exact ⟨sm',fun a b => chart_coupling a b sm' smF
      (potential_moments sm.continuous hj₀ hj₁ hu) hM⟩

end LJ.Exp.Deformation
