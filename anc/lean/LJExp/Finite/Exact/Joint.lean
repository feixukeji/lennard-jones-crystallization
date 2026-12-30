import LJExp.Finite.Exact.WallProduct
import LJExp.Finite.Exact.FiniteRatio

/-! # A finite common vibration ratio on both sides of the critical spacing -/

open Filter Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open Dictionary Deformation
open Pinned (ee ee_mono)

variable {m n tp η β u J κ B : ℝ} {p : Geometry} {χ : ℝ → ℝ}

def jointRatio (m n tp η β u : ℝ) (p : Geometry) (χ : ℝ → ℝ) (κ B J : ℝ) :=
  max (uniformRatio m n tp β u p χ κ B J) (branchRatio m n η β u p χ κ B J)

def jointLoss (m n tp η β : ℝ) (p : Geometry) (χ : ℝ → ℝ) (κ α J u : ℝ) :=
  Real.log (jointRatio m n tp η β u p χ κ (Real.exp (α*β)) J).toReal / (β*u^2*bn n u)

lemma one_le_joint : 1 ≤ jointRatio m n tp η β u p χ κ B J :=
  (le_max_left _ _).trans (le_max_left _ _)

private theorem both_sides (hn : 2 < n) (hm : n < m) (tp : ℝ) :
    ∃ η c R q : ℝ, 0 < η ∧ η ≤ 1/2 ∧ 0 < c ∧ 4 ≤ R ∧ 0 < q ∧ q ≤ 1/50 ∧
    ∀ t ∈ Icc (1-η) tp, ∀ {M : ℕ} (Y : Fin M → Plane) (K : Fin M → Prop),
      let y := Gen.resc (ell m n t) Y
      (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) → clean K y q R →
      ∀ v, Labels.Locked K v → c * shortSq y v ≤ Gap.harmonic m n Y v := by
  obtain ⟨a,S,b,ha,hS,hb,_,h₁⟩ := Gap.local_harmonic hn hm
    (ell_pos hn hm one_pos) (ell_le hn hm le_rfl)
  obtain ⟨e,he,he',h₂⟩ := left_interval ((Vibration.ell_cont m n one_pos).eventually h₁)
  obtain ⟨d,T,w,hd,_,hw,hw',h₃⟩ := Gap.uniform_harmonic hn hm tp
  refine ⟨e,min a d,max S T,min b w,he,he',lt_min ha hd,hS.trans (le_max_left _ _),
    lt_min hb hw,(min_le_right _ _).trans hw',?_⟩
  intro t ht M Y K y hs hc v hv
  rcases le_total t 1 with h|h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (shortSq_nn _ _)).trans
      (h₂ t ⟨ht.1,h⟩ Y K hs (hc.mono (min_le_left _ _) (le_max_left _ _)) v hv)
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (shortSq_nn _ _)).trans
    (h₃ t ⟨h,ht.2⟩ Y K hs (hc.mono (min_le_right _ _) (le_max_right _ _)) v hv)

theorem joint_price (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k η A R q : ℝ, 0 < k ∧ 0 < η ∧ η ≤ 1/2 ∧ 0 < A ∧ 10 ≤ R ∧ 0 < q ∧ q ≤ 1/50 ∧
    ∀ {κ : ℝ}, 0 < κ → κ ≤ k → ∀ p : Geometry, R ≤ p.r → p.q ≤ q →
    ∀ {β t u : ℝ}, 0 < β → t ∈ Icc (1-η) tp → 1 ≤ u →
    ∀ J : ℝ, 0 < J → ∀ σ ∈ Icc 0 J, ∀ B : ℝ, 1 ≤ B →
    ∀ {N M : ℕ} {c : Fiber N} {z : c.Space},
      let d := canonical m n β t u
      c.Facts d p → z ∈ c.sites d p → ∀ e : Fin M ≃ c.Survivors d p z,
      c.keptTilt d p χ κ (Subtype.val ∘ e) 0 ≤ ee (allowance d p χ κ B J σ c z +
        ((A+J)*c.l - J*Real.log (2*B)*Comparison.strainCost c d p)) := by
  obtain ⟨e,a,R,q,he,he',ha,hR,hq,hq',h⟩ := both_sides hn hm tp
  let b := a/8
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨k,hk,happrox⟩ := Gap.physical_approx hn hm hχ (ell_pos hn hm (one_pos.trans htp)) hb
  obtain ⟨k',e',F,hk',he₀,_,hF,hf⟩ := Reference.bounded hn hm hχ htp
  refine ⟨min k k',min e e',F+|Real.log (Real.pi/b)|,3*R,q,lt_min hk hk',lt_min he he₀,
    (min_le_left _ _).trans he',by positivity,by linarith,hq,hq',?_⟩
  intro κ hκ hκ' p hr hp β t u hβ ht _ J _ σ hσ B _ N M c z d f hz E
  have ht₁ := (sub_le_sub_left (min_le_left e e') 1).trans ht.1
  have ht₀ : 0 < t := by linarith
  let Y := c.Y d p ∘ (Subtype.val ∘ E)
  have hc : clean (anchors E) (coordinates E) q R :=
    (show clean (anchors E) (coordinates E) p.q (p.r/3) from clean_at_mean f hz E).mono hp
      (by linarith)
  have h₁ := h t ⟨ht₁,ht.2⟩ Y (anchors E) (kept_separation f hz E) hc
  have h₂ := happrox hκ (hκ'.trans (min_le_left _ _)) hβ (Vibration.ell_lower hn hm ht₀ ht.2)
    Y (anchors E) (kept_separation f hz E) (kept_buffer f hz E)
  have h₃ : c.keptTilt d p χ κ (Subtype.val ∘ E) 0 ≤ ee (c.l * Real.log (Real.pi/b)) := by
    refine le_trans (lintegral_mono fun w => ee_mono ?_) (forest_gauss f hz E hb)
    rw [zero_apply,add_zero]
    apply neg_le_neg
    have h₄ := (abs_le.mp (h₂ 0 _ (locked E w)).1).1
    change b*shortSq (Gen.resc (ell m n t) Y) _ ≤ Comparison.vibrationEnergy m n χ κ β Y _
    unfold b at h₄ ⊢
    linarith only [h₄,h₁ _ (locked E w)]
  have h₄ := (abs_le.mp (hf hκ (hκ'.trans (min_le_right _ _)) hβ
    (show t ∈ Icc (1-e') tp from ⟨(sub_le_sub_left (min_le_right _ _) _).trans ht.1,ht.2⟩))).1
  have hA : 0 ≤ Comparison.keptArea c d p z :=
    div_nonneg (Faces.occupied_nonneg _ _ _) (by positivity)
  refine h₃.trans (ee_mono ?_)
  unfold allowance
  change -F ≤ fBeta d.m d.n χ κ d.β d.ℓ at h₄
  have hl := Nat.cast_nonneg (α := ℝ) c.l
  linarith only [mul_nonneg hσ.1 hA,mul_le_mul_of_nonneg_right h₄ hl,
    mul_le_mul_of_nonneg_right hσ.2 hl,
    mul_le_mul_of_nonneg_right (le_abs_self (Real.log (Real.pi/b))) hl]

theorem joint_finite (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k η₀ R q : ℝ, 0 < k ∧ 0 < η₀ ∧ η₀ ≤ 1/2 ∧ 10 ≤ R ∧ 0 < q ∧ q ≤ 1/50 ∧
    ∀ {κ : ℝ}, 0 < κ → κ ≤ k → ∀ p : Geometry, R ≤ p.r → p.q ≤ q →
    ∀ J : ℝ, 0 < J → ∃ C : ℝ, 0 < C ∧
    ∀ {η β u B : ℝ}, 0 < η → η ≤ η₀ → 0 < β → 1 ≤ u → 1 ≤ B →
      (∀ t ∈ Icc (1-η) tp, ∀ σ ∈ Icc 0 J,
        vibrationRatio (canonical m n β t u) p χ κ B J σ ≤ ee (C*u^2)) ∧
      jointRatio m n tp η β u p χ κ B J ≤ ee (C*u^2) := by
  obtain ⟨k,e,A,R,q,hk,he,he',hA,hR,hq,hq',h⟩ := joint_price hn hm hχ htp
  refine ⟨k,e,R,q,hk,he,he',hR,hq,hq',?_⟩
  intro κ hκ hκ' p hr hp J hJ
  let P := Labels.packing (aLJ/ell m n tp*2)
  have hP : 0 ≤ P := sq_nonneg _
  let C := (A+J)*(P+1)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro η β u B hη hη' hβ hu hB
  have h₁ (t) (ht : t ∈ Icc (1-η) tp) (σ) (hσ : σ ∈ Icc 0 J) :
      vibrationRatio (canonical m n β t u) p χ κ B J σ ≤ ee (C*u^2) := by
    have ht' : t ∈ Icc (1-e) tp := ⟨(sub_le_sub_left hη' _).trans ht.1,ht.2⟩
    let d := canonical m n β t u
    apply (ratio_le_iff _ _ _ _ _ _ _ (by positivity)).mpr
    intro N c f z hz M E
    refine iInf_le_of_le 0 ((h hκ hκ' p hr hp hβ ht' hu J hJ σ hσ B hB f hz E).trans (ee_mono ?_))
    have ht₀ : 0 < t := by linarith [ht'.1]
    have hl : (c.l:ℝ) ≤ P*u^2 := packed_positive (d := d) hn hm ht₀ hu ht.2 f
    have hs : 0 ≤ Comparison.strainCost c d p :=
      add_nonneg (Nat.cast_nonneg _) (Labels.strain_nonneg _ _)
    have hw := mul_nonneg (mul_nonneg hJ.le (Real.log_nonneg (by linarith : 1 ≤ 2*B))) hs
    refine add_le_add le_rfl ((sub_le_self _ hw).trans ?_)
    unfold C
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_right
      (by linarith) (sq_nonneg _))) (by positivity)
  have h₂ : 1 ≤ ee (C*u^2) := by
    simpa only [ee,Real.exp_zero,ENNReal.ofReal_one] using ee_mono (by positivity : 0 ≤ C*u^2)
  have h₃ : (0:ℝ) ∈ Icc 0 J := ⟨le_rfl,hJ.le⟩
  refine ⟨h₁,max_le (max_le h₂ ?_) (max_le h₂ ?_)⟩
  · exact iSup_le fun t => iSup_le fun ht => iInf_le_of_le 0 (iInf_le_of_le h₃
      (h₁ t ⟨by linarith [ht.1],ht.2.le⟩ 0 h₃))
  exact iInf_le_of_le (fun _ => 0) (iInf_le_of_le (zero_stress η hJ)
    (iSup_le fun t => iSup_le fun ht => h₁ t ⟨ht.1.1,ht.1.2.trans htp.le⟩ 0 h₃))

end LJ.Exp.Finite.Exact
