import LJExp.Finite.Exact.Surface
import LJExp.Finite.Exact.Signed

/-! # Which centred integrals can still affect the common error?

Both the infimum over stresses and the one over tilts may be unattained.
The tolerance below is additive in the logarithm. The count restriction
and the presence of a retained pin follow from the forest estimate.
-/

open Filter Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary
open Pinned (ee ee_mono)

variable {m n tp η β u J κ B α D : ℝ} {p : Geometry} {χ : ℝ → ℝ}

lemma branch_le_iff (hd : 0 ≤ D) :
    branchRatio m n η β u p χ κ B J ≤ ee D ↔
      ∀ δ : ℝ, 0 < δ → ∃ f : ℝ → ℝ, admissibleStress η J f ∧
        ∀ t ∈ stressWindow m n η β J,
          vibrationRatio (canonical m n β t u) p χ κ B J (f t) ≤ ee (D+δ) := by
  have h₁ : 1 ≤ ee D := by simpa only [ee,Real.exp_zero,ENNReal.ofReal_one] using ee_mono hd
  rw [branchRatio,max_le_iff,and_iff_right h₁]
  let X := ⨅ f : ℝ → ℝ, ⨅ _ : admissibleStress η J f, ⨆ t ∈ stressWindow m n η β J,
    vibrationRatio (canonical m n β t u) p χ κ B J (f t)
  constructor
  · intro h δ hδ
    have h₂ : ee D < ee (D+δ) :=
      (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr (Real.exp_lt_exp.mpr (by linarith))
    obtain ⟨f,hf⟩ := iInf_lt_iff.mp (h.trans_lt h₂)
    obtain ⟨hs,hf⟩ := iInf_lt_iff.mp hf
    exact ⟨f,hs,fun t => iSup_le_iff.mp (iSup_le_iff.mp hf.le t)⟩
  intro h
  have hx (δ : ℝ) (hδ : 0 < δ) : X ≤ ee (D+δ) := by
    obtain ⟨f,hs,hf⟩ := h δ hδ
    exact iInf_le_of_le f (iInf_le_of_le hs (iSup_le fun t => iSup_le (hf t)))
  have hf : X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hx 1 one_pos)
  change X ≤ ee D
  rw [ee,← ENNReal.toReal_le_toReal hf ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rcases ENNReal.toReal_nonneg (a := X) |>.eq_or_lt with h₀|h₀
  · exact h₀.symm.le.trans (Real.exp_pos _).le
  rw [← Real.log_le_iff_le_exp h₀]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  exact (Real.log_le_iff_le_exp h₀).mpr
    (ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (hx δ hδ))

theorem joint_surface_iff (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k e A P R q : ℝ, 0 < k ∧ 0 < e ∧ e ≤ 1/2 ∧ 0 < A ∧ 0 < P ∧
    10 ≤ R ∧ 0 < q ∧ q ≤ 1/50 ∧
    ∀ {κ : ℝ}, 0 < κ → κ ≤ k → ∀ p : Geometry, R ≤ p.r → p.q ≤ q →
    ∀ η J α : ℝ, 0 < η → η ≤ e → 0 < J → 0 < α →
    ∀ᶠ β : ℝ in atTop, ∀ u D : ℝ, 1 ≤ u → 0 ≤ D →
    let B := Real.exp (α*β)
    let E := D*(β*u^2*bn n u)
    let test := fun (t σ δ : ℝ) =>
      let d := canonical m n β t u
      ∀ N : ℕ, (N:ℝ) ≤ P*u^2 → ∀ c : Fiber N, c.Facts d p → c.k < c.l →
        E+δ+J*Real.log (2*B)*Comparison.strainCost c d p < (A+J)*c.l →
        ∀ z ∈ c.sites d p, ∀ M : ℕ, ∀ g : Fin M ≃ c.Survivors d p z,
          (∃ i, Deformation.anchors g i) →
          (⨅ b, c.keptTilt d p χ κ (Subtype.val ∘ g) b) ≤
            ee (allowance d p χ κ B J σ c z + (E+δ))
    jointLoss m n tp η β p χ κ α J u ≤ D ↔
      (∀ t ∈ Ioo 1 tp, ∀ δ : ℝ, 0 < δ → ∃ σ ∈ Icc 0 J, test t σ δ) ∧
      (∀ δ : ℝ, 0 < δ → ∃ f : ℝ → ℝ, admissibleStress η J f ∧
        ∀ t ∈ stressWindow m n η β J, test t (f t) δ) := by
  obtain ⟨k₁,e₁,A,R₁,q₁,hk₁,he₁,he₁',hA,hR₁,hq₁,hq₁',h₁⟩ := joint_price hn hm hχ htp
  obtain ⟨k₂,e₂,R₂,q₂,hk₂,he₂,_,_,hq₂,_,h₂⟩ := joint_finite hn hm hχ htp
  let P := Labels.packing (aLJ/ell m n tp*2)
  have hP : 0 ≤ P := sq_nonneg _
  refine ⟨min k₁ k₂,min e₁ e₂,A,2*P+1,max R₁ R₂,min q₁ q₂,lt_min hk₁ hk₂,lt_min he₁ he₂,
    (min_le_left _ _).trans he₁',hA,by positivity,hR₁.trans (le_max_left _ _),lt_min hq₁ hq₂,
    (min_le_left _ _).trans hq₁',?_⟩
  intro κ hk hk' p hr hq η J α hη hη' hJ hα
  simp only [le_min_iff,max_le_iff] at hk' hη' hr hq
  obtain ⟨C,_,hC⟩ := h₂ hk hk'.2 p hr.2 hq.2 J hJ
  have htend : Tendsto (fun β : ℝ => J*(α*β)) atTop atTop :=
    (tendsto_id.const_mul_atTop hα).const_mul_atTop hJ
  filter_upwards [eventually_gt_atTop 0,htend.eventually_ge_atTop (A+J)] with β hβ hj u D hu hD B E test
  have hB : 1 ≤ B := Real.one_le_exp (mul_pos hα hβ).le
  have hlog : A+J ≤ J*Real.log (2*B) := by
    unfold B
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
    exact hj.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.log_nonneg (by norm_num))) hJ.le)
  have hb := bn_pos n hu
  have hE : 0 ≤ E := by unfold E; positivity
  let X := jointRatio m n tp η β u p χ κ B J
  have hf : X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC hη hη'.2 hβ hu hB).2
  have hx : 0 < X.toReal := ENNReal.toReal_pos (one_pos.trans_le one_le_joint).ne' hf
  have he : jointLoss m n tp η β p χ κ α J u ≤ D ↔ X ≤ ee E := by
    change Real.log X.toReal / (β*u^2*bn n u) ≤ D ↔ X ≤ ee E
    rw [div_le_iff₀ (by positivity),Real.log_le_iff_le_exp hx,ee,
      ← ENNReal.toReal_le_toReal hf ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have key (t) (ht : t ∈ Icc (1-e₁) tp) (σ) (hσ : σ ∈ Icc 0 J) (δ) (hδ : 0 < δ) :
      vibrationRatio (canonical m n β t u) p χ κ B J σ ≤ ee (E+δ) ↔ test t σ δ := by
    rw [ratio_le_iff _ _ _ _ _ _ _ (add_nonneg hE hδ.le)]
    refine ⟨fun h N _ c f _ _ z hz M g _ => h N c f z hz M g,?_⟩
    intro h N c f z hz M g
    let d := canonical m n β t u
    let S := Comparison.strainCost c d p
    by_cases hs : E+δ+J*Real.log (2*B)*S < (A+J)*c.l
    · have ht₀ : 0 < t := by linarith [ht.1]
      have hl : (c.l:ℝ) ≤ P*u^2 := packed_positive (d := d) hn hm ht₀ hu ht.2 f
      have hkS : (c.k:ℝ) ≤ S := le_add_of_nonneg_right (Labels.strain_nonneg _ _)
      have hkl : (c.k:ℝ) < c.l := by
        apply lt_of_mul_lt_mul_left _ (show 0 ≤ A+J by positivity)
        exact (mul_le_mul hlog hkS (Nat.cast_nonneg _) (by linarith)).trans_lt
          (lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hs)
      have hn₀ : (N:ℝ) ≤ (2*P+1)*u^2 := by
        linarith only [hl,hkl,sq_nonneg u,show (c.k:ℝ)+c.l=N by exact_mod_cast c.counts]
      have hk' : c.k < c.l := Nat.cast_lt.mp hkl
      have hpos : 0 < Fintype.card c.I := Nat.zero_lt_of_lt hk'
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp hpos
      exact h N hn₀ c f hk' hs z hz M g (Deformation.kept_anchor f hz g i)
    have h₃ := h₁ hk hk'.1 p hr.1 hq.1 hβ ht hu J hJ σ hσ B hB f hz g
    exact iInf_le_of_le 0 (h₃.trans (ee_mono
      (add_le_add le_rfl (sub_le_iff_le_add.mpr (le_of_not_gt hs)))))
  rw [he]
  unfold X jointRatio
  rw [max_le_iff,uniform_le_iff hE,branch_le_iff hE]
  refine and_congr ?_ ?_
  · exact forall_congr' fun t => forall_congr' fun ht => forall_congr' fun δ => forall_congr' fun hδ =>
      exists_congr fun σ => and_congr_right fun hσ => key t ⟨by linarith [ht.1],ht.2.le⟩ σ hσ δ hδ
  exact forall_congr' fun δ => forall_congr' fun hδ => exists_congr fun f =>
    and_congr_right fun hs => forall_congr' fun t => forall_congr' fun ht =>
      key t ⟨(sub_le_sub_left hη'.1 _).trans ht.1.1,ht.1.2.trans htp.le⟩ (f t) (hs.2 t ht.1) δ hδ

end LJ.Exp.Finite.Exact
