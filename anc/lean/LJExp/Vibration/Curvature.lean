import LJExp.Vibration.Bond

/-! # Uniform curvature of the nonlinear remainder in scaled coordinates

For a unit vector `w`, differentiate twice in the relative scale `s`, keeping
`y` fixed. The resulting Hessian difference times `χ(‖y‖)` has compact support
and its first two displacement derivatives vanish when `s=0`. Compactness gives
a uniform estimate. Two applications of the mean-value theorem in `s` restore
the factor `s²`, without any differentiation under an integral.
-/

open Filter Set Topology

namespace LJ.Exp.Vibration
open LJ LJ.Low

noncomputable section

variable {χ : ℝ → ℝ} {w : Plane} {s ε : ℝ}

def curvature (χ : ℝ → ℝ) (p : ℝ) (a : ℝ × Plane) (y : Plane) : ℝ :=
  χ ‖y‖ * (bf (pH p (a.2 + a.1 • y)) y y - bf (pH p a.2) y y)

lemma smooth_cutoff (hχ : IsCutoff χ) (y : Plane) :
    ContDiffAt ℝ 2 (fun v : Plane => χ ‖v‖) y := by
  by_cases hy : y = 0
  · subst y
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Plane) one_pos] with v hv
    exact hχ.one _ (norm_nonneg _) (mem_ball_zero_iff.mp hv).le
  exact ((hχ.smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))).contDiffAt).comp y
    (contDiffAt_id.norm ℝ hy)

private lemma smooth_pH {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z d : E → Plane} {x : E} (p : ℝ) (hz : ContDiffAt ℝ 2 z x) (hd : ContDiffAt ℝ 2 d x)
    (h : z x ≠ 0) : ContDiffAt ℝ 2 (fun a => bf (pH p (z a)) (d a) (d a)) x := by
  have h₀ : ‖z x‖ ^ 2 ≠ 0 := by positivity
  simp only [bf_pH]
  have hr := hz.norm_sq ℝ
  exact (hr.rpow contDiffAt_const h₀).mul
    ((contDiffAt_const.mul ((hd.norm_sq ℝ).div hr h₀)).add
      (contDiffAt_const.mul (((ContDiffAt.inner ℝ hz hd).div hr h₀).pow 2)))

private lemma smooth_curvature (hχ : IsCutoff χ) (p : ℝ) (hw : ‖w‖ = 1) (y : Plane) :
    ContDiffAt ℝ 2 (Function.uncurry (curvature χ p)) ((0, w), y) := by
  have h : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have hc : ContDiffAt ℝ 2 (fun x : (ℝ × Plane) × Plane => χ ‖x.2‖) ((0, w), y) :=
    (smooth_cutoff hχ y).comp (f := Prod.snd) ((0, w), y) contDiffAt_snd
  have hz : ContDiffAt ℝ 2 (fun x : (ℝ × Plane) × Plane => x.1.2 + x.1.1 • x.2) ((0, w), y) :=
    contDiffAt_fst.snd.add (contDiffAt_fst.fst.smul contDiffAt_snd)
  exact hc.mul ((smooth_pH p hz contDiffAt_snd (by simpa using h)).sub
    (smooth_pH p contDiffAt_fst.snd contDiffAt_snd h))

private lemma partial_smooth {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ × Plane → Plane → G} {a : ℝ × Plane} {y : Plane} {n : WithTop ℕ∞}
    (h : ContDiffAt ℝ (n + 1) (Function.uncurry f) (a, y)) :
    ContDiffAt ℝ n (Function.uncurry fun b => fderiv ℝ (f b)) (a, y) := by
  let g := fun x : (ℝ × Plane) × Plane => f x.1
  have hg : ContDiffAt ℝ (n + 1) (Function.uncurry g) ((a, y), y) :=
    h.comp (f := fun x : ((ℝ × Plane) × Plane) × Plane => (x.1.1, x.2))
      ((a, y), y) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact hg.fderiv (g := Prod.snd) contDiffAt_snd le_rfl

private lemma zero_curvature (y : Plane) :
    ‖fderiv ℝ (fderiv ℝ (fun _ : Plane => (0 : ℝ))) y‖ = 0 := by
  have e : fderiv ℝ (fun _ : Plane => (0 : ℝ)) = fun _ => 0 :=
    funext fun x => (hasFDerivAt_const (0 : ℝ) x (𝕜 := ℝ)).fderiv
  rw [e, (hasFDerivAt_const (0 : Plane →L[ℝ] ℝ) y (𝕜 := ℝ)).fderiv]
  exact @norm_zero (Plane →L[ℝ] Plane →L[ℝ] ℝ) _

private lemma small_curvature (hχ : IsCutoff χ) (p : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| ≤ δ → ∀ w : Plane, ‖w‖ = 1 →
      ∀ y : Plane, ContDiffAt ℝ 2 (curvature χ p (s, w)) y ∧
        ‖fderiv ℝ (fderiv ℝ (curvature χ p (s, w))) y‖ ≤ ε := by
  let P := fun s : ℝ => fun q : Plane × Plane =>
    ContDiffAt ℝ 2 (curvature χ p (s, q.1)) q.2 ∧
    ‖fderiv ℝ (fderiv ℝ (curvature χ p (s, q.1))) q.2‖ ≤ ε
  have hK := (isCompact_sphere (0 : Plane) 1).prod (isCompact_closedBall (0 : Plane) 2)
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q ∈ Metric.sphere (0 : Plane) 1 ×ˢ
      Metric.closedBall (0 : Plane) 2, P s q := by
    refine hK.eventually_forall_of_forall_eventually ?_
    rintro ⟨w, y⟩ ⟨hw, -⟩
    have hw' : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw
    have h := smooth_curvature hχ p hw' y
    have h₂ := (partial_smooth (n := 0) (partial_smooth (n := 1) h)).continuousAt
    have h₀ : curvature χ p (0, w) = fun _ => 0 := by ext; simp [curvature]
    have h₃ := h₂.norm.eventually (gt_mem_nhds (a := ε) (by
      change ‖fderiv ℝ (fderiv ℝ (curvature χ p (0, w))) y‖ < ε
      rw [h₀, zero_curvature]; exact he))
    have ht : Tendsto (fun x : ℝ × Plane × Plane => ((x.1, x.2.1), x.2.2))
        (𝓝 (0, w, y)) (𝓝 ((0, w), y)) :=
      ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd).tendsto _
    filter_upwards [ht.eventually (h.eventually (by norm_num)), ht.eventually h₃] with x hx hx'
    exact ⟨hx.comp x.2.2 (contDiffAt_const.prodMk contDiffAt_id), hx'.le⟩
  obtain ⟨δ, hd, hδ⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨δ / 2, half_pos hd, fun s hs w hw y => ?_⟩
  rcases le_or_gt ‖y‖ 2 with hy | hy
  · have h : s ∈ Metric.ball (0 : ℝ) δ := by rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith
    exact hδ h (w, y) ⟨by simpa [Metric.mem_sphere] using hw, mem_closedBall_zero_iff.mpr hy⟩
  · have h : curvature χ p (s, w) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hy)] with x hx
      rw [curvature, hχ.zero _ hx.le, zero_mul]
    refine ⟨contDiffAt_const.congr_of_eventuallyEq h, ?_⟩
    rw [h.fderiv.fderiv_eq, zero_curvature]; exact he.le

private lemma second_diff_bound {f : Plane → ℝ} (he : 0 < ε)
    (h : ∀ x, ContDiffAt ℝ 2 f x ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ε) (x y : Plane) :
    |f (x + y) + f (x - y) - 2 * f x| ≤ 2 * ε * ‖y‖ ^ 2 := by
  let B := Metric.closedBall x ‖y‖
  have hx : x ∈ B := Metric.mem_closedBall_self (norm_nonneg y)
  have h₁ (z : Plane) (hz : z ∈ B) : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ ε * ‖y‖ := by
    have ht := (convex_closedBall x ‖y‖).norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ f) (𝕜 := ℝ) (C := ε) (fun t _ =>
        ((h t).1.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
      (fun t _ => (h t).2) hx hz
    exact ht.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz) he.le)
  have h₂ (z : Plane) (hz : z ∈ B) := (convex_closedBall x ‖y‖).norm_image_sub_le_of_norm_fderiv_le'
    (f := f) (fun t _ => (h t).1.differentiableAt (by norm_num)) h₁ hx hz
  have a := h₂ (x + y) (by simp [B, Metric.mem_closedBall])
  have b := h₂ (x - y) (by simp [B, Metric.mem_closedBall])
  simp only [add_sub_cancel_left, sub_sub_cancel_left, map_neg, norm_neg, Real.norm_eq_abs,
    abs_le] at a b
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

def rem (χ : ℝ → ℝ) (p : ℝ) (w : Plane) (s : ℝ) (y : Plane) :=
  χ ‖y‖ * ((‖w + s • y‖ ^ 2) ^ (-p) - (‖w‖ ^ 2) ^ (-p) - s * pL p w y -
    s ^ 2 * bf (pH p w) y y / 2)

private def slopeRem (χ : ℝ → ℝ) (p : ℝ) (w : Plane) (s : ℝ) (y : Plane) :=
  χ ‖y‖ * (pL p (w + s • y) y - pL p w y - s * bf (pH p w) y y)

private lemma rem_derivs (hχ : IsCutoff χ) (p : ℝ) (hw : ‖w‖ = 1) (hs : |s| ≤ 1 / 8)
    (y : Plane) :
    HasDerivAt (fun b => rem χ p w b y) (slopeRem χ p w s y) s ∧
    HasDerivAt (fun b => slopeRem χ p w b y) (curvature χ p (s, w) y) s := by
  rcases le_or_gt 2 ‖y‖ with hy | hy
  · simp only [rem, slopeRem, curvature, hχ.zero _ hy, zero_mul]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  have hn : w + s • y ≠ 0 := by
    intro h
    have h' : ‖w‖ = |s| * ‖y‖ := by rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_smul,
      Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hy.le (abs_nonneg s)]
  have h₂ : HasDerivAt (fun b : ℝ => pL p (w + b • y) y)
      (bf (pH p (w + s • y)) y y) s := by
    have h' : HasDerivAt (fun t : ℝ => pL p (w + s • y + t • y) y)
        (bf (pH p (w + s • y)) y y) (s - s) := by rw [sub_self]; exact pow_second p hn y
    have h'' := h'.comp s (h := fun b : ℝ => b - s) ((hasDerivAt_id' s).sub_const s)
    rw [mul_one] at h''
    exact h''.congr_of_eventuallyEq (Eventually.of_forall fun b => by
      dsimp only [Function.comp_apply]
      rw [sub_smul, show w + s • y + (b • y - s • y) = w + b • y by abel])
  constructor
  · have h := ((((pow_first p w y hn).sub_const ((‖w‖ ^ 2) ^ (-p))).fun_sub
      ((hasDerivAt_id' s).mul_const (pL p w y))).fun_sub
        (((hasDerivAt_pow 2 s).mul_const (bf (pH p w) y y)).div_const 2)).const_mul (χ ‖y‖)
    refine h.congr_deriv ?_
    simp only [slopeRem, Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul]
    ring
  · simpa only [slopeRem, curvature, one_mul] using
      ((h₂.sub_const (pL p w y)).fun_sub
        ((hasDerivAt_id' s).mul_const (bf (pH p w) y y))).const_mul (χ ‖y‖)

theorem rem_second (hχ : IsCutoff χ) (p : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| ≤ δ → ∀ w : Plane, ‖w‖ = 1 → ∀ x y : Plane,
      |rem χ p w s (x+y) + rem χ p w s (x-y) - 2 * rem χ p w s x| ≤ ε * s ^ 2 * ‖y‖ ^ 2 := by
  obtain ⟨δ, hd, h⟩ := small_curvature hχ p (half_pos he)
  let r := min δ (1 / 8)
  refine ⟨r, lt_min hd (by norm_num), fun s hs w hw x y => ?_⟩
  let sd := fun f : Plane → ℝ => f (x+y) + f (x-y) - 2 * f x
  have d₁ (b : ℝ) (hb : |b| ≤ r) (v : Plane) := rem_derivs hχ p hw (hb.trans (min_le_right _ _)) v
  have d₂ (b : ℝ) (hb : |b| ≤ r) : |sd (curvature χ p (b,w))| ≤ ε * ‖y‖ ^ 2 := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      second_diff_bound (half_pos he) (h b (hb.trans (min_le_left _ _)) w hw) x y
  have h₁ (b : ℝ) (hb : |b| ≤ r) :
      HasDerivAt (fun t => sd (rem χ p w t)) (sd (slopeRem χ p w b)) b :=
    ((d₁ b hb (x+y)).1.fun_add (d₁ b hb (x-y)).1).fun_sub ((d₁ b hb x).1.const_mul 2)
  have h₂ (b : ℝ) (hb : |b| ≤ r) :
      HasDerivAt (fun t => sd (slopeRem χ p w t)) (sd (curvature χ p (b,w))) b :=
    ((d₁ b hb (x+y)).2.fun_add (d₁ b hb (x-y)).2).fun_sub ((d₁ b hb x).2.const_mul 2)
  have he' : 0 ≤ ε * ‖y‖ ^ 2 := by positivity
  have h₃ := step_bound (k := 1) h₁ (by simp [sd, rem]) he' (fun b hb =>
    step_bound (k := 0) h₂ (by simp [sd, slopeRem]) he'
      (fun t ht => by rw [pow_zero, mul_one]; exact d₂ t ht) hb) hs
  rw [sq_abs] at h₃
  exact h₃.trans_eq (by ring)

end
end LJ.Exp.Vibration
