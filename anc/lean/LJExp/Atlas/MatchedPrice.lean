import LJExp.Atlas.Period

/-! # Costs of a finite torus for a density-matched fibre -/

open MeasureTheory Filter Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Atlas
open LJ Dictionary Deformation Pinned Comparison
open LJ.Exp.Vibration (mass mass_pos)

variable {N M j : ℕ} {d : Box} {p : Geometry} {f : Fiber N} {z : f.Space}
  {m n κ β t tp α L a C D E σ J : ℝ} {χ : ℝ → ℝ}

lemma geometry (hn : 2 < n) (hm : n < m) (hk : 0 < κ)
    {R q τ : ℝ} (hq : 0 < q) (hq' : q ≤ 1/50) (hτ : 0 < τ) :
    ∃ p : Geometry, p.q = q ∧ p.τ₀ = q ∧ R ≤ p.r ∧ p.τ ≤ τ ∧ p.δ/(1-p.δ) ≤ κ := by
  obtain ⟨p,hp,e,h,_,hr,ht⟩ := geometry_exists (r₀ := R) (Gen.spacing_pos hn hm) one_pos
    one_pos hk hq hq' hq le_rfl one_pos hτ
  exact ⟨p,e,h,hr,ht,hp.cutoff⟩

lemma pick (hf : f.Facts d p) : ∃ z ∈ f.sites d p, ∃ M : ℕ, Nonempty (Fin M ≃ f.Survivors d p z) := by
  obtain ⟨z,hz⟩ := nonempty_of_measure_ne_zero hf.positive
  exact ⟨z,hz,_,⟨(Fintype.equivFin (f.Survivors d p z)).symm⟩⟩

lemma empty_price (hf : f.Facts d p) (hz : z ∈ f.sites d p) (e : Fin M ≃ f.Survivors d p z)
    (hp : ¬∃ i, anchors e i) (hJ : 0 < J) (hL : 1 ≤ d.L) (χ : ℝ → ℝ) (κ : ℝ) :
    Vibrations d p χ κ J (J*d.L^(2-(1:ℝ))) f := by
  obtain ⟨hl,hv⟩ := no_pin hf hz e hp χ κ
  have hs : 0 ≤ strainCost f d p := add_nonneg (Nat.cast_nonneg _) (Labels.strain_nonneg _ _)
  have hlog := Real.log_nonneg (by linarith : 1 ≤ 2*d.L)
  refine ⟨z,hz,M,e,fun η he => ⟨0,hv.le.trans ?_⟩⟩
  rw [hl,Nat.cast_zero,zero_mul]
  exact (show (1:ℝ≥0∞) = ee 0 by simp [ee]).le.trans (ee_mono (by positivity))

lemma choose_stars (hf : f.Facts d p) (hz : z ∈ f.sites d p) (e : Fin M ≃ f.Survivors d p z)
    {r : ℝ} (hr : 3*(r+4) ≤ p.r) :
    Nonempty (Labels.Stars (Gap.far (anchors e) (coordinates e) r) p.q (coordinates e)) :=
  Gap.stars ((show clean (anchors e) (coordinates e) p.q (p.r/3) from
    clean_at_mean hf hz e).mono le_rfl (by linarith : r+4 ≤ p.r/3)) p.ok.test

lemma row_price (h : Regime d) (ht : d.t ∈ Ioo 1 tp) (hN : rT d.m d.n d.t =
    densityBox d.m d.n d.L N) (hf : f.Facts d p) (hz : z ∈ f.sites d p)
    (e : Fin M ≃ f.Survivors d p z) (hc : 0 < C) (hd : 0 < D) (hJ : 0 < J)
    (hσ : σ ∈ Icc 0 C) (hF : |fB d.m d.n χ κ d.β (index d.L) d.ℓ -
      fBeta d.m d.n χ κ d.β d.ℓ| ≤ D*Vibration.rate (index d.L)) :
    let j := period (index d.L)
    let P := population d.m d.n tp
    let S := strainCost f d p
    let price := finalPrice (C+J) D P
    ∀ b, f.keptTilt d p χ κ (Subtype.val ∘ e) b ≤
        ee (f.l*Vibration.free d.m d.n χ κ d.β d.ℓ j + σ*(keptArea f d p z-f.l) +
          C*(S + (mass j/2)*f.l)*H j + E) →
      f.keptTilt d p χ κ (Subtype.val ∘ e) b ≤
        ee (f.l*fBeta d.m d.n χ κ d.β d.ℓ + price*Real.log (2*d.L)*S +
          price*d.L^(2-(1:ℝ)) + (E-J*S*H j)) := by
  intro j P S price b hb
  have hp : 0 < P := population_pos h.hn h.hm (ht.1.trans ht.2)
  have hcount : (f.l:ℝ) ≤ P*d.L^2 :=
    (Nat.cast_le.mpr ((Nat.le_add_left _ _).trans_eq f.counts)).trans
      (matched_number h.hn h.hm h.side ht hN)
  have hk : (f.k:ℝ) ≤ S := le_add_of_nonneg_right (Labels.strain_nonneg _ _)
  have hs := (Nat.cast_nonneg _).trans hk
  have hH := zero_le_one.trans (H_one j)
  have hσ' : σ ∈ Icc 0 (C+J) := ⟨hσ.1,hσ.2.trans (le_add_of_nonneg_right hJ.le)⟩
  rw [Vibration.fB_eq] at hF
  have h₁ := absorb h.side (add_pos hc hJ) hd hp hσ' (matched_area h hf hN hz).1 hk hs
    (Nat.cast_nonneg _) hcount hF (E := 0) (by positivity)
  change f.l*Vibration.free d.m d.n χ κ d.β d.ℓ j + σ*(keptArea f d p z-f.l) +
    (C+J)*(S+(mass j/2)*f.l)*H j+0 ≤
      f.l*fBeta d.m d.n χ κ d.β d.ℓ + price*Real.log (2*d.L)*S +
        price*d.L^(2-(1:ℝ)) at h₁
  refine hb.trans (ee_mono ?_)
  have := mass_pos j
  linarith only [h₁,show 0 ≤ J*mass j*f.l*H j by positivity]

theorem periods (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k D : ℝ, 0 < k ∧ 0 < D ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {κ β t : ℝ}, 0 < κ → κ ≤ k → 0 < β → t ∈ Ioo 1 tp →
      1 ≤ L ∧ 20*(4*L/ell m n t) ≤ period (index L) ∧
      |fB m n χ κ β (index L) (ell m n t) - fBeta m n χ κ β (ell m n t)| ≤
        D*Vibration.rate (index L) := by
  obtain ⟨k,η,D,hk,hη,_,hD,b,h⟩ := Vibration.fB_limit hn hm hχ htp
  refine ⟨k,D,hk,hD,?_⟩
  filter_upwards [eventually_ge_atTop 1,period_room (ell_pos hn hm (one_pos.trans htp)),
    index_tendsto.eventually_ge_atTop b] with L hL hl hj
  intro κ β t hκ hκ' hβ ht
  exact ⟨hL,hl _ (Vibration.ell_lower hn hm (one_pos.trans ht.1) ht.2.le),
    (h hκ hκ' hη le_rfl hβ).2 _ hj _ ⟨by linarith [ht.1],ht.2.le⟩⟩

end LJ.Exp.Atlas
