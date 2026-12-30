import LJExp.Finite.Exact.Forest

/-! # The residual supremum is finite, uniformly in the particle count

The area-order bound applies to every allowed stress. Only fibres with
few pins and small total strain relative to the number of free sites can
require a finer comparison.
-/

open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary
open Pinned (ee ee_mono)

variable {N : ℕ} {m n tp L t β κ J σ B : ℝ} {χ : ℝ → ℝ}
    {p : Geometry} {d : Box} {c : Fiber N}

/-- For the surface-scale application one can take `D = C * β * L`.
The infimum runs over linear fields on the free coordinates only. -/
theorem ratio_le_iff (d : Box) (p : Geometry) (χ : ℝ → ℝ)
    (κ B J σ : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    vibrationRatio d p χ κ B J σ ≤ ee D ↔
    ∀ N : ℕ, ∀ c : Fiber N, c.Facts d p → ∀ z ∈ c.sites d p, ∀ M : ℕ,
    ∀ e : Fin M ≃ c.Survivors d p z,
      (⨅ b, c.keptTilt d p χ κ (Subtype.val ∘ e) b) ≤ ee (allowance d p χ κ B J σ c z + D) := by
  have h₁ : 1 ≤ ee D := by simpa only [ee,Real.exp_zero,ENNReal.ofReal_one] using ee_mono hD
  simp only [vibrationRatio,max_le_iff,h₁,true_and,iSup_le_iff]
  have h (x : ℝ≥0∞) (a : ℝ) : x * ee (-a) ≤ ee D ↔ x ≤ ee (a+D) := by
    have he : ee D = ee (a+D) * ee (-a) := by rw [← ee_add]; congr 1; ring
    rw [he,ENNReal.mul_le_mul_iff_left
      (show ee (-a) ≠ 0 from (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') ENNReal.ofReal_ne_top]
  simp only [h]

lemma packed_positive (hn : 2 < d.n) (hm : d.n < d.m) (ht₀ : 0 < d.t)
    (hL : 1 ≤ d.L) (ht : d.t ≤ tp) (f : c.Facts d p) :
    (c.l:ℝ) ≤ Labels.packing (aLJ/ell d.m d.n tp*2)*d.L^2 := by
  have hl : 0 < d.ℓ := ell_pos hn hm ht₀
  have hl' := ell_pos hn hm (ht₀.trans_le ht)
  have ha := aLJ_pos
  obtain ⟨z,hz⟩ := nonempty_of_measure_ne_zero f.positive
  refine Labels.pack_good p.ok.test hL (by positivity) (x := Gen.resc d.ℓ (c.Y d p))
    ⟨0,fun i => ?_⟩ (fun i : c.I => i.val) Subtype.val_injective
    (fun i => Faces.free_clean p.ok (f.atMean hz) i.1 i.2)
  rw [sub_zero,Gen.resc,norm_smul,Real.norm_of_nonneg (by positivity),mul_assoc]
  have h₁ : ‖c.Y d p i‖ ≤ 2*d.L :=
    Local.norm_le_of_coord fun j => by rw [abs_of_nonneg (f.square i j).1]; exact (f.square i j).2
  exact mul_le_mul (div_le_div_of_nonneg_left ha.le hl'
    (Vibration.ell_lower hn hm ht₀ ht)) h₁ (norm_nonneg _) (by positivity)

lemma packed_free (h : Regime d) (ht : d.t ≤ tp) (f : c.Facts d p) :
    (c.l:ℝ) ≤ Labels.packing (aLJ/ell d.m d.n tp*2)*d.L^2 :=
  packed_positive h.hn h.hm (one_pos.trans h.ht) h.side ht f

theorem residual_price (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k₀ C : ℝ, 0 < k₀ ∧ 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k₀ →
    ∃ R q : ℝ, 10 ≤ R ∧ 0 < q ∧ q ≤ 1/50 ∧ ∀ p : Geometry, R ≤ p.r → p.q ≤ q →
    ∀ {β t L : ℝ}, 0 < β → t ∈ Ioo 1 tp → 1 ≤ L →
    ∀ J : ℝ, 0 < J → ∀ σ ∈ Icc 0 J, ∀ B : ℝ, 1 ≤ B →
    ∀ {N M : ℕ} {c : Fiber N} {z : c.Space},
      let d := canonical m n β t L
      c.Facts d p → z ∈ c.sites d p → ∀ e : Fin M ≃ c.Survivors d p z,
      c.keptTilt d p χ κ (Subtype.val ∘ e) 0 ≤ ee (allowance d p χ κ B J σ c z +
        ((C+J)*c.l - J*Real.log (2*B)*Comparison.strainCost c d p)) := by
  obtain ⟨k₁,b,_,hk₁,_,hb,_,h₁⟩ := Deformation.kept_gap hn hm hχ htp
  obtain ⟨k₂,η,F,hk₂,hη,_,hF,h₂⟩ := Reference.bounded hn hm hχ htp
  refine ⟨min k₁ k₂,F+|Real.log (Real.pi/b)|,lt_min hk₁ hk₂,by positivity,?_⟩
  intro κ hκ hκ'
  obtain ⟨R,q,hR,hq,hq',h₃⟩ := h₁ κ hκ (hκ'.trans (min_le_left _ _))
  refine ⟨R,q,hR,hq,hq',?_⟩
  intro p hr hp β t L hβ ht hL J _ σ hσ B _ N M c z d f hz e
  obtain ⟨_,h₄⟩ := h₃ p hr hp hβ ht hL f hz e
  have h₅ : c.keptTilt d p χ κ (Subtype.val ∘ e) 0 ≤ ee (c.l * Real.log (Real.pi/b)) := by
    refine le_trans (lintegral_mono fun w => ee_mono ?_) (forest_gauss f hz e hb)
    rw [zero_apply,add_zero]
    exact neg_le_neg (h₄ 0 w).1
  have hf := (abs_le.mp (h₂ hκ (hκ'.trans (min_le_right _ _)) hβ
    (show t ∈ Icc (1-η) tp from ⟨by linarith [ht.1],ht.2.le⟩))).1
  have hA : 0 ≤ Comparison.keptArea c d p z :=
    div_nonneg (Faces.occupied_nonneg _ _ _) (by positivity)
  refine h₅.trans (ee_mono ?_)
  unfold allowance
  change -F ≤ fBeta d.m d.n χ κ d.β d.ℓ at hf
  have hl := Nat.cast_nonneg (α := ℝ) c.l
  linarith only [mul_nonneg hσ.1 hA,mul_le_mul_of_nonneg_right hf hl,
    mul_le_mul_of_nonneg_right hσ.2 hl,
    mul_le_mul_of_nonneg_right (le_abs_self (Real.log (Real.pi/b))) hl]

/-- In particular, for the stated small tolerances `uniformRatio` can
always be logged as a finite, positive real. The target surface estimate
would replace `L²` by `β L² b_n(L)` when the latter is smaller. -/
theorem finite_ratio (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k₀ →
    ∃ R q : ℝ, 10 ≤ R ∧ 0 < q ∧ q ≤ 1/50 ∧ ∀ p : Geometry, R ≤ p.r → p.q ≤ q →
    ∀ J : ℝ, 0 < J → ∃ C : ℝ, 0 < C ∧ ∀ {β L B : ℝ}, 0 < β → 1 ≤ L → 1 ≤ B →
      (∀ t ∈ Ioo 1 tp, ∀ σ ∈ Icc 0 J,
        vibrationRatio (canonical m n β t L) p χ κ B J σ ≤ ee (C*L^2)) ∧
      uniformRatio m n tp β L p χ κ B J ≤ ee (C*L^2) := by
  obtain ⟨k,A,hk,hA,h⟩ := residual_price hn hm hχ htp
  refine ⟨k,hk,?_⟩
  intro κ hκ hκ'
  obtain ⟨R,q,hR,hq,hq',hh⟩ := h κ hκ hκ'
  refine ⟨R,q,hR,hq,hq',?_⟩
  intro p hr hp J hJ
  let P := Labels.packing (aLJ/ell m n tp*2)
  have hP : 0 ≤ P := sq_nonneg _
  let C := (A+J)*(P+1)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro β L B hβ hL hB
  have h₁ (t) (ht : t ∈ Ioo 1 tp) (σ) (hσ : σ ∈ Icc 0 J) :
      vibrationRatio (canonical m n β t L) p χ κ B J σ ≤ ee (C*L^2) := by
    let d := canonical m n β t L
    apply (ratio_le_iff _ _ _ _ _ _ _ (by positivity)).mpr
    intro N c f z hz M e
    refine iInf_le_of_le 0 ((hh p hr hp hβ ht hL J hJ σ hσ B hB f hz e).trans (ee_mono ?_))
    have hl₀ := packed_free (d := canonical m n β t L) (tp := tp) (p := p) (c := c)
      (canonical_regime hn hm hβ ht.1 hL) ht.2.le f
    have hl : (c.l:ℝ) ≤ P*L^2 := hl₀
    have hs : 0 ≤ Comparison.strainCost c d p :=
      add_nonneg (Nat.cast_nonneg _) (Labels.strain_nonneg _ _)
    have hw := mul_nonneg (mul_nonneg hJ.le (Real.log_nonneg (by linarith : 1 ≤ 2*B))) hs
    unfold C
    refine add_le_add le_rfl ((sub_le_self _ hw).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_right
      (by linarith) (sq_nonneg _))) (by positivity)
  refine ⟨h₁,max_le ?_ (iSup_le fun t => iSup_le fun ht =>
    iInf_le_of_le 0 (iInf_le_of_le (show (0:ℝ) ∈ Icc 0 J from ⟨le_rfl,hJ.le⟩)
      (h₁ t ht 0 ⟨le_rfl,hJ.le⟩)))⟩
  simpa only [ee,Real.exp_zero,ENNReal.ofReal_one] using ee_mono (by positivity : 0 ≤ C*L^2)

end LJ.Exp.Finite.Exact
