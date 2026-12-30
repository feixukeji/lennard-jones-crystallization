import LJExp.Deformation.Remove

/-! # Optimal tilt and point bounds for pinned gradient energies -/

open MeasureTheory Finset
noncomputable section
namespace LJ.Exp.Deformation
open LJ Vibration Pinned

variable {I : Type} [Fintype I] {N : ℕ} {c D : ℝ} {y : Fin N → Plane}
    {K : (I → Plane) → ℝ} {T : (I → Plane) →L[ℝ] (Fin N → Plane)}

lemma short_scale (y u : Fin N → Plane) (r : ℝ) :
    shortSq y (r • u) = r^2 * shortSq y u := by
  simp only [shortSq,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [short,short]
  split
  · rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  · rw [mul_zero]

omit [Fintype I] in
lemma observed_gap (hc : 0 < c) (hD : 0 < D)
    (hs : ∀ x w, c * shortSq y (T w) ≤ K (x+w)+K (x-w)-2*K x)
    (G : (I → Plane) →L[ℝ] Plane)
    (hg : ∀ w, ‖G w‖^2 ≤ D*shortSq y (T w))
    (x w : I → Plane) :
    ‖G (x-w)‖^2 ≤ (4*D/c) * (K x+K w-2*K ((2:ℝ)⁻¹ • (x+w))) := by
  have h := hs ((2:ℝ)⁻¹ • (x+w)) ((2:ℝ)⁻¹ • (x-w))
  rw [show (2:ℝ)⁻¹ • (x+w) + (2:ℝ)⁻¹ • (x-w) = x by module,
    show (2:ℝ)⁻¹ • (x+w) - (2:ℝ)⁻¹ • (x-w) = w by module,map_smul,short_scale] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith only [mul_le_mul_of_nonneg_left h hD.le,
    mul_le_mul_of_nonneg_left (hg (x-w)) hc.le]

lemma point_minorant (hc : 0 < c) (hD : 0 < D)
    (h : ∀ w, c*shortSq y (T w) ≤ K w)
    (hp : ∀ w i, ‖w i‖^2 ≤ D*shortSq y (T w)) :
    ∃ b : ℝ, 0 < b ∧ ∀ w, b*(∑ i, ‖w i‖^2) ≤ K w := by
  refine ⟨c / ((Fintype.card I+1)*D),by positivity,fun w => le_trans ?_ (h w)⟩
  have h₁ := sum_le_sum (s := univ) fun i _ => hp w i
  rw [sum_const,card_univ,nsmul_eq_mul] at h₁
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₁ hc.le,
    mul_nonneg (mul_pos hc hD).le (shortSq_nn y (T w))]

def variance (c D : ℝ) := 32*Real.exp 1^2*(4*D/c)

lemma variance_pos (hc : 0 < c) (hD : 0 < D) : 0 < variance c D := by
  unfold variance; positivity

lemma centered_field (hc : 0 < c) (hD : 0 < D) (hk : Continuous K)
    (h : ∀ w, c*shortSq y (T w) ≤ K w)
    (hs : ∀ x w, c * shortSq y (T w) ≤ K (x+w)+K (x-w)-2*K x)
    (hp : ∀ w i, ‖w i‖^2 ≤ D*shortSq y (T w)) :
    ∃ B, minimum K B ∧
      Moments (fun w => K w+B w) (variance c D) ∧
      (∀ L : (I → Plane) →L[ℝ] ℝ,
        (∫ w, L w ∂Pinned.density (fun x => K x+B x)) = 0) ∧
      ∀ G : (I → Plane) →L[ℝ] Plane, ∀ a : ℝ, 0 < a →
        (∀ w, ‖G w‖^2 ≤ a * shortSq y (T w)) →
        Mean (Pinned.density (fun x => K x+B x)) (fun x => ‖G x‖^2)
          (variance c a * part (fun x => K x+B x)) := by
  obtain ⟨b,hb,h₁⟩ := point_minorant hc hD h hp
  obtain ⟨B,hB⟩ := minimum_exists hk hb h₁
  refine ⟨B,hB,hB.moments hk hb h₁ (show 0 < 4*D/c by positivity) (fun i =>
    observed_gap hc hD hs (ContinuousLinearMap.proj i) (fun w => hp w i)),
    fun L => (hB.centered hk hb h₁ L).2,?_⟩
  intro G a ha hh
  exact hB.observation hk hb h₁ (by positivity) G (observed_gap hc ha hs G hh)

def logScale (d : ℝ) := 128*overlap*(1+Real.log (1+200*d))

lemma logScale_pos {d : ℝ} (hd : 0 ≤ d) : 0 < logScale d := by
  have hp : 0 < overlap := by have := mesh_pos; have := aLJ_pos; unfold overlap; positivity
  have hl : 0 ≤ Real.log (1+200*d) := Real.log_nonneg (by linarith)
  unfold logScale; positivity

open Dictionary
variable {M : ℕ} {f : Fiber N} {d : Box} {p : Geometry} {z : f.Space}

def lifted (e : Fin M ≃ f.Survivors d p z) (χ : ℝ → ℝ) (κ : ℝ) (x : f.Space) :=
  Comparison.vibrationEnergy d.m d.n χ κ d.β (f.Y d p ∘ (Subtype.val ∘ e))
    (f.retained (Subtype.val ∘ e) x)

lemma lifted_cont (h : Regime d) (hf : f.Facts d p)
    (e : Fin M ≃ f.Survivors d p z) {χ : ℝ → ℝ} {κ : ℝ}
    (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8) : Continuous (lifted e χ κ) := by
  let T := f.retained (Subtype.val ∘ e)
  have hi := hf.injective.comp (Subtype.val_injective.comp e.injective)
  unfold lifted Comparison.vibrationEnergy
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j hj => ?_
  exact (continuous_Wz _ _ hχ hk hk' h.hb (sub_ne_zero.mpr (hi.ne (mem_Ioi.mp hj).ne))).comp
    (show Continuous (fun x => T x i - T x j) by fun_prop)

lemma lifted_observations (h : Regime d) (hf : f.Facts d p) (hz : z ∈ f.sites d p)
    (e : Fin M ≃ f.Survivors d p z) {χ : ℝ → ℝ} {κ : ℝ}
    (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8) (hc : 0 < c)
    (hgap : ∀ x w : f.Space,
      let J := lifted e χ κ
      let S := shortSq (coordinates e) (f.retained (Subtype.val ∘ e) w)
      c*S ≤ J w ∧ c*S ≤ J (x+w) + J (x-w) - 2*J x) :
    let J := lifted e χ κ
    let D := variance c (logScale (4*d.L/d.ℓ))
    let T := f.retained (Subtype.val ∘ e)
    ∃ B, minimum J B ∧ Moments (fun w => J w+B w) D ∧
      (∀ L : f.Space →L[ℝ] ℝ, (∫ w, L w ∂Pinned.density (fun x => J x+B x)) = 0) ∧
      (∀ i, Mean (Pinned.density (fun x => J x+B x)) (fun w => ‖T w i‖^2)
        (D * part (fun x => J x+B x))) ∧
      ∀ i j, Mean (Pinned.density (fun x => J x+B x)) (fun w => ‖T w j-T w i‖^2)
        (variance c (logScale (length (coordinates e) i j)) * part (fun x => J x+B x)) := by
  intro J D T
  have hL := h.side
  have hl := h.spacing
  have hD := logScale_pos (d := 4*d.L/d.ℓ) (by positivity)
  obtain ⟨B,hB,hm,zero,obs⟩ := centered_field hc hD (lifted_cont h hf e hχ hk hk')
    (fun w => (hgap 0 w).1) (fun x w => (hgap x w).2) (kept_point h hf hz e)
  let F := fun i => (ContinuousLinearMap.proj i).comp T
  refine ⟨B,hB,hm,zero,fun i => obs (F i) _ hD ?_,fun i j =>
    obs (F j-F i) _ (logScale_pos (div_nonneg (norm_nonneg _) aLJ_pos.le)) (fun w =>
      kept_pair hf hz e w i j)⟩
  intro w
  by_cases hi : i ∈ Set.range (retainedIndex hz e)
  · obtain ⟨r,rfl⟩ := hi
    change ‖f.retained (Subtype.val ∘ e) w _‖^2 ≤ _
    rw [retained_free hz e]
    exact kept_point h hf hz e w r
  change ‖f.retained (Subtype.val ∘ e) w i‖^2 ≤ _
  rw [retained_fixed hz e w i hi,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg hD.le (shortSq_nn _ _)

end LJ.Exp.Deformation
