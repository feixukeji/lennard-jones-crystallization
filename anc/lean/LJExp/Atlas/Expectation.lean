import LJExp.Atlas.Stress

/-! # The contribution of the reference field to the pressure -/

open Finset MeasureTheory Filter Set Topology
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Gap Vibration Pinned
open Labels (Flag Stars)

variable {I : Type} {P K : I → Prop} {q n ℓ A B m κ β c R H₀ : ℝ} {χ : ℝ → ℝ}
  {y Y : I → Plane} (s : Stars P q y) {F : Plane → Plane → ℝ} {L : Response}

lemma Expansion.cont (h : Expansion F n ℓ A L) (hl : 0 < ℓ) (v : NZ) (a : Plane) :
    Continuous (fun x => L v x a) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  let g := fun t : Plane => A * Vibration.wt n v * (‖a‖/Vibration.rad v) * (‖t‖+‖t-x‖)*‖t-x‖
  have hg : Continuous g := by unfold g; fun_prop
  have ht : Tendsto g (𝓝 x) (𝓝 0) := by simpa [ContinuousAt,g] using hg.continuousAt (x := x)
  exact squeeze_zero (fun _ => norm_nonneg _) (fun t => by
    rw [Real.norm_eq_abs]; exact h.diff hl v a t x) ht

lemma work_cont (h : Expansion F n ℓ A L) (hl : 0 < ℓ) (hf : Forces F n ℓ B)
    (z : Flag I) (v : NZ) : Continuous (Function.uncurry (work s F ℓ L z v)) := by
  have hd := (hf v).1.continuous_fderiv (by norm_num)
  exact ((h.cont hl v (changeBase s ℓ z v)).comp (continuous_snd.sub continuous_fst)).add
    ((hd.comp (continuous_snd.sub continuous_fst)).clm_apply
      ((twist s z v).continuous.comp continuous_snd))

variable [Fintype I] {M : ℕ} [NeZero M]

lemma periodicWork_cont (h : Expansion F n ℓ A L) (hl : 0 < ℓ) (hf : Forces F n ℓ B) :
    Continuous (periodicWork s F ℓ L (M := M)) := by
  unfold periodicWork
  refine continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun z _ => ?_
  exact (work_cont s h hl hf z v).comp
    (show Continuous (fun u : Tor M → Plane => (u i,u (i+offset M v.1))) by fun_prop)

def prediction (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (L : Response) (M : ℕ) [NeZero M] :=
  -Pinned.average (Vibration.energy m n χ κ β ℓ M) (periodicWork s (Wz m n χ κ β) ℓ L) / (M:ℝ)^2 / 12

lemma expected_stress (hp : ∀ i, ¬K i → ¬P i)
    (hl : 0 < ℓ) (hn : 2 < n) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : Expansion (Wz m n χ κ β) n ℓ A L) (hf : Forces (Wz m n χ κ β) n ℓ B)
    (hm : Moments (Vibration.energy m n χ κ β ℓ M) H₀)
    (hi : Integrable (compression m n χ κ β ℓ) (density (Vibration.energy m n χ κ β ℓ M))) :
    let T := Vibration.energy m n χ κ β ℓ M
    let W := periodicWork s (Wz m n χ κ β) ℓ L (M := M)
    Integrable W (density T) ∧
      |prediction s m n χ κ β ℓ L M -
        (Pinned.average T (compression m n χ κ β ℓ) / (M:ℝ)^2) * (dilation s/6)| ≤
        (16*A*ℓ+8*B)*budget K q y*weightSum n*H₀/12 := by
  intro T W
  let C := (16*A*ℓ+8*B)*budget K q y*weightSum n
  let G := compression m n χ κ β ℓ (M := M)
  let X := fun u => W u + 2*dilation s*G u
  have hc : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity) (budget_nn _ _ _)) (weightSum_nonneg _)
  have hmean : Mean (density T) (fun u => C*massSq u) (C*((M:ℝ)^2*(H₀*part T))) := by
    refine ((Mean.sum univ hm.site).mul hc).mono ?_
    rw [sum_const,card_univ,card_tor,nsmul_eq_mul,Nat.cast_pow]
  have he (u) : ‖X u‖ ≤ C*massSq u := by
    rw [Real.norm_eq_abs]; exact periodic_stress s hp hl hA hB hn h hf u
  have hG : Integrable (fun u => 2*dilation s*G u) (density T) := hi.const_mul _
  have hX : Integrable X (density T) := hmean.int.mono'
    ((periodicWork_cont s h hl hf).aestronglyMeasurable.add hG.aestronglyMeasurable)
    (Eventually.of_forall he)
  have hW : Integrable W (density T) := by
    simpa only [X,add_sub_cancel_right] using hX.sub' hG
  have hi' := (norm_integral_le_integral_norm (μ := density T) X).trans
    ((integral_mono hX.norm hmean.int he).trans hmean.le)
  have ep : 0 < part T := hm.pos
  have hM : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  refine ⟨hW,?_⟩
  have eq : prediction s m n χ κ β ℓ L M -
      (Pinned.average T G/(M:ℝ)^2)*(dilation s/6) =
      -(∫ u, X u ∂density T) / (part T*(M:ℝ)^2*12) := by
    change -Pinned.average T W / (M:ℝ)^2 / 12 - _ = _
    unfold X
    rw [integral_add hW hG,integral_const_mul,Pinned.average,Pinned.average]
    field_simp; ring
  rw [eq,abs_div,abs_neg,abs_of_pos (by positivity : 0 < part T*(M:ℝ)^2*12),
    div_le_iff₀ (by positivity),← Real.norm_eq_abs]
  exact hi'.trans_eq (by unfold C; ring)

lemma area_stress (hl : 0 < ℓ) (hn : 2 < n) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : Expansion (Wz m n χ κ β) n ℓ A L) (hf : Forces (Wz m n χ κ β) n ℓ B)
    (hm : Moments (Vibration.energy m n χ κ β ℓ M) H₀)
    (hi : Integrable (compression m n χ κ β ℓ) (density (Vibration.energy m n χ κ β ℓ M)))
    (hc : Pinned.average (Vibration.energy m n χ κ β ℓ M) (compression m n χ κ β ℓ) / (M:ℝ)^2 ∈ Icc 0 c)
    (s : Stars P q (Gen.resc ℓ Y)) (hp : ∀ i, ¬K i → ¬P i)
    {D : ℝ} (hD : 0 ≤ D) (hy : Labels.Square 1 D Y)
    (hR : 0 ≤ R) (harea : (Real.sqrt 3/2*ℓ^2)⁻¹*D^2 - Labels.lCount K ≤ R) :
    prediction s m n χ κ β ℓ L M ≤
      c*(R/2+Labels.strain q (Gen.resc ℓ Y)+2*Labels.kCount K) +
      (16*A*ℓ+8*B)*budget K q (Gen.resc ℓ Y)*weightSum n*H₀/12 := by
  have hu := (abs_le.mp (expected_stress s hp hl hn hA hB h hf hm hi).2).2
  have hv := dilation_area hl s hp hD hy
  have hw := Labels.strain_nonneg q (Gen.resc ℓ Y)
  have he := mul_le_mul_of_nonneg_left (hv.trans (show _ ≤ R/2+
      Labels.strain q (Gen.resc ℓ Y)+2*Labels.kCount K by linarith only [harea])) hc.1
  exact (sub_le_iff_le_add'.mp hu).trans (add_le_add
    (he.trans (mul_le_mul_of_nonneg_right hc.2 (by positivity))) le_rfl)

end LJ.Exp.Atlas
