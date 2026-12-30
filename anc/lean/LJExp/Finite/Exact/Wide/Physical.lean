import LJExp.Finite.Exact.Wide.Intrinsic
import LJExp.Atlas.Rotation

/-! # The retained physical field for spacings on either side of one -/

open Filter Set MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Finite.Exact.Wide
open Dictionary Deformation Pinned

variable {m n tp : ℝ} {χ : ℝ → ℝ}

private theorem harmonic_both (hn : 2 < n) (hm : n < m) (tp : ℝ) :
    ∃ η c R q : ℝ, 0 < η ∧ η ≤ 1/2 ∧ 0 < c ∧ 4 ≤ R ∧ 0 < q ∧ q ≤ 1/50 ∧
    ∀ t ∈ Icc (1-η) tp, ∀ {M : ℕ} (Y : Fin M → Plane) (K : Fin M → Prop),
      let y := Gen.resc (ell m n t) Y
      (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) → clean K y q R →
      ∀ v, Labels.Locked K v → c * shortSq y v ≤ Gap.harmonic m n Y v := by
  obtain ⟨a,S,b,ha,hS,hb,_,h₁⟩ := Gap.local_harmonic hn hm
    (ell_pos hn hm one_pos) (ell_le hn hm le_rfl)
  obtain ⟨e,he,he',h₂⟩ := interval ((Vibration.ell_cont m n one_pos).eventually h₁)
  obtain ⟨d,T,w,hd,_,hw,hw',h₃⟩ := Gap.uniform_harmonic hn hm tp
  refine ⟨e,min a d,max S T,min b w,he,he',lt_min ha hd,hS.trans (le_max_left _ _),
    lt_min hb hw,(min_le_right _ _).trans hw',?_⟩
  intro t ht M Y K y hs hc v hv
  rcases le_total t 1 with h|h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (shortSq_nn _ _)).trans
      (h₂ t ⟨ht.1,h⟩ Y K hs (hc.mono (min_le_left _ _) (le_max_left _ _)) v hv)
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (shortSq_nn _ _)).trans
    (h₃ t ⟨h,ht.2⟩ Y K hs (hc.mono (min_le_right _ _) (le_max_right _ _)) v hv)

theorem physical (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k η c R q : ℝ, 0 < k ∧ 0 < η ∧ η ≤ 1/2 ∧ 0 < c ∧
      4 ≤ R ∧ 0 < q ∧ q ≤ 1/50 ∧
    ∀ {κ β t : ℝ}, 0 < κ → κ ≤ k → 0 < β → t ∈ Icc (1-η) tp →
    ∀ {N : ℕ} (Y : Fin N → Plane) (K : Fin N → Prop),
      let y := Gen.resc (ell m n t) Y
      (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) → clean K y q R →
      ∀ u v, Labels.Locked K v →
      let J := Comparison.vibrationEnergy m n χ κ β Y
      c * shortSq y v ≤ J v ∧ c * shortSq y v ≤ J (u+v) + J (u-v) - 2*J u := by
  obtain ⟨η,c,R,q,hη,hη',hc,hR,hq,hq',h⟩ := harmonic_both hn hm tp
  have ha := ell_pos hn hm (one_pos.trans htp)
  obtain ⟨k,hk,happrox⟩ := Gap.physical_approx hn hm hχ ha (show 0 < c/8 by positivity)
  refine ⟨k,η,c/8,R,q,hk,hη,hη',by positivity,hR,hq,hq',?_⟩
  intro κ β t hκ hκ' hb ht N Y K y hs hclean u v hv J
  have hbuf : Buffered K y := hclean.mono hq' (by linarith : 2 ≤ R)
  have hl := Vibration.ell_lower hn hm (by linarith [ht.1] : 0 < t) ht.2
  have hg := h t ht Y K hs hclean v hv
  obtain ⟨h₁,h₂⟩ := happrox hκ hκ' hb hl Y K hs hbuf u v hv
  dsimp only [J,y]
  constructor <;> linarith only [hg,(abs_le.mp h₁).1,(abs_le.mp h₂).1,
    mul_nonneg hc.le (shortSq_nn y v)]

variable {N M : ℕ} {d : Box} {f : Fiber N} {p : Geometry} {z : f.Space}

lemma diameter (hl : 0 < d.ℓ) (hf : f.Facts d p)
    (e : Fin M ≃ f.Survivors d p z) (i j : Fin M) :
    length (coordinates e) i j ≤ 4*d.L/d.ℓ := by
  have hy (k : Fin N) : ‖f.Y d p k‖ ≤ 2*d.L :=
    Local.norm_le_of_coord fun a => by rw [abs_of_nonneg (hf.square k a).1]; exact (hf.square k a).2
  rw [length,coordinates,Labels.resc_norm hl,Function.comp_apply,Function.comp_apply,
    mul_div_right_comm,div_right_comm,div_self aLJ_pos.ne',one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (by simp only [Function.comp_apply]; linarith only [hy (e i).1,hy (e j).1])) hl.le

lemma point (hl : 0 < d.ℓ) (hf : f.Facts d p) (hz : z ∈ f.sites d p)
    (e : Fin M ≃ f.Survivors d p z) (u : f.Space) (i : f.I) :
    ‖u i‖^2 ≤ logScale (4*d.L/d.ℓ) * shortSq (coordinates e) (f.retained (Subtype.val ∘ e) u) := by
  obtain ⟨j,hj⟩ := kept_anchor hf hz e i
  have h := kept_pair hf hz e u j (retainedIndex hz e i)
  dsimp only at h
  rw [retained_free hz e,locked e u j hj,sub_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.log_le_log ?_
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (diameter hl hf e _ _) (by norm_num)))))
      (mul_nonneg (by norm_num) overlap_nonneg)) (shortSq_nn _ _))
  have := aLJ_pos
  unfold length; positivity

theorem mass_remove (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k η c R q : ℝ, 0 < k ∧ 0 < η ∧ η ≤ 1/2 ∧ 0 < c ∧
      10 ≤ R ∧ 0 < q ∧ q ≤ 1/50 ∧
    ∀ {κ : ℝ}, 0 < κ → κ ≤ k → ∀ p : Geometry, R ≤ p.r → p.q ≤ q →
    ∀ {β t L u : ℝ}, 0 < β → t ∈ Icc (1-η) tp → 1 ≤ L → 0 < u →
    ∀ {N M : ℕ} {f : Fiber N} {z : f.Space},
    let d := canonical m n β t L
    f.Facts d p → z ∈ f.sites d p → ∀ e : Fin M ≃ f.Survivors d p z,
    ∀ {P : Fin M → Prop} (s : Labels.Stars P p.q (coordinates e)),
      let T := f.retained (Subtype.val ∘ e)
      let Y := f.Y d p ∘ (Subtype.val ∘ e)
      ∃ B, f.keptTilt d p χ κ (Subtype.val ∘ e) B ≤
        ee (Euclidean.value (Atlas.actual m n χ κ β Y s T) u + variance c (logScale (4*L/d.ℓ))*u*f.l) := by
  obtain ⟨k,η,c,R,q,hk,hη,hη',hc,hR,hq,hq',h⟩ := physical hn hm hχ htp
  refine ⟨min k (1/8),η,c,3*R,q,by positivity,hη,hη',hc,by linarith,hq,hq',?_⟩
  intro κ hκ hκ' p hr hp β t L u hb ht hL hu N M f z d hf hz e P s T Y
  have hl : 0 < d.ℓ := ell_pos hn hm (by linarith [ht.1] : 0 < t)
  have hd := logScale_pos (d := 4*L/d.ℓ) (by positivity)
  have hclean : clean (anchors e) (coordinates e) q R :=
    (show clean (anchors e) (coordinates e) p.q (p.r/3) from clean_at_mean hf hz e).mono
      hp (by linarith)
  have hig : Function.Injective Y := hf.injective.comp (Subtype.val_injective.comp e.injective)
  have sm : Continuous (lifted e χ κ) :=
    (Euclidean.smooth_vibration m n hχ hκ (hκ'.trans (min_le_right _ _)) hb hig T).continuous
  have hg (x w : f.Space) :
      c * shortSq (coordinates e) (T w) ≤ lifted e χ κ w ∧
      c * shortSq (coordinates e) (T w) ≤
        lifted e χ κ (x+w) + lifted e χ κ (x-w) - 2*lifted e χ κ x := by
    simp only [lifted,map_add,map_sub]
    exact h hκ (hκ'.trans (min_le_left _ _)) hb ht Y (anchors e)
      (kept_separation hf hz e) hclean (T x) (T w) (locked e w)
  obtain ⟨B,hB,hM,_⟩ := centered_field hc hd sm (fun w => (hg 0 w).1)
    (fun x w => (hg x w).2) (point hl hf hz e)
  obtain ⟨b,hb',hbase⟩ := point_minorant hc hd (fun w => (hg 0 w).1) (point hl hf hz e)
  have hp₀ (w) := (mul_nonneg hc.le (shortSq_nn _ _)).trans (hg 0 w).1
  have hs (x w) := (mul_nonneg hc.le (shortSq_nn _ _)).trans (hg x w).2
  exact ⟨B,(centred_mass sm hp₀ hs hb' hbase hB hM hu).trans
    (ee_mono (add_le_add (Atlas.rotation_value hz e s χ κ hu sm hp₀ hs) le_rfl))⟩

end LJ.Exp.Finite.Exact.Wide
