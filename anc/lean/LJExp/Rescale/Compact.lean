import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith

/-! # Uniformity on compact intervals for a pointwise limit of convex functions -/

open Set Filter Topology
namespace LJ.Exp.Rescale

variable {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}

private theorem near_point (hc : ∀ b : ℝ, 0 < b → ConvexOn ℝ (Ioi 0) (f b))
    (hp : ∀ x : ℝ, 1 < x → Tendsto (fun b => f b x) atTop (𝓝 (g x)))
    (x : ℝ) (hx : 1 < x) {ε : ℝ} (he : 0 < ε) :
    ∃ U ∈ 𝓝 x, ∀ᶠ b : ℝ in atTop, ∀ y ∈ U, |f b y - g y| ≤ ε := by
  let u := (1 + x) / 2
  let v := x + 1
  have hu : 1 < u := by unfold u; linarith
  have hv : 1 < v := by unfold v; linarith
  have hux : u < x := by unfold u; linarith
  have hxv : x < v := by unfold v; linarith
  have hxu : u ∈ Ioi (0 : ℝ) \ {x} := ⟨show 0 < u by linarith, hux.ne⟩
  have hxv' : v ∈ Ioi (0 : ℝ) \ {x} := ⟨show 0 < v by linarith, hxv.ne'⟩
  let M := |slope g x u| + |slope g x v| + 1
  have hM : 0 < M := by unfold M; positivity
  have hu' : -M < slope g x u := by
    unfold M
    linarith [neg_abs_le (slope g x u), abs_nonneg (slope g x v)]
  have hv' : slope g x v < M := by
    unfold M
    linarith [le_abs_self (slope g x v), abs_nonneg (slope g x u)]
  have hs (z : ℝ) (hz : 1 < z) :
      Tendsto (fun b => slope (f b) x z) atTop (𝓝 (slope g x z)) := by
    simp only [slope_def_field]
    exact ((hp z hz).sub (hp x hx)).div_const _
  have he4 : 0 < ε / 4 := by positivity
  let U := Ioo u v ∩ Metric.ball x (ε / 4 / M)
  have hU : U ∈ 𝓝 x := inter_mem (Ioo_mem_nhds hux hxv) (Metric.ball_mem_nhds _ (by positivity))
  have h : ∀ᶠ b : ℝ in atTop, ∀ y ∈ U, |f b y - g x| ≤ ε / 2 := by
    filter_upwards [eventually_gt_atTop 0, (hs u hu).eventually (lt_mem_nhds hu'),
      (hs v hv).eventually (gt_mem_nhds hv'), (hp x hx).eventually (Metric.ball_mem_nhds _ he4)]
      with b hb h1 h2 h3 y hy
    rw [Real.dist_eq] at h3
    have h4 : |f b y - f b x| ≤ ε / 4 := by
      by_cases hxy : y = x
      · rw [hxy, sub_self, abs_zero]; exact he4.le
      have hy' : y ∈ Ioi (0 : ℝ) \ {x} := ⟨show 0 < y by linarith [hy.1.1], hxy⟩
      have hmono := (hc b hb).slope_mono (show x ∈ Ioi (0 : ℝ) from by
        exact show 0 < x by linarith)
      have h5 : |slope (f b) x y| ≤ M :=
        abs_le.mpr ⟨h1.le.trans (hmono hxu hy' hy.1.1.le),
          (hmono hy' hxv' hy.1.2.le).trans h2.le⟩
      have h6 := hy.2
      rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ hM] at h6
      rw [slope_def_field, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))] at h5
      linarith
    linarith [abs_sub_le (f b y) (f b x) (g x)]
  refine ⟨U, hU, ?_⟩
  filter_upwards [h] with b hb y hy
  have hgy : |g y - g x| ≤ ε / 2 :=
    le_of_tendsto (((hp y (hu.trans hy.1.1)).sub_const (g x)).abs)
      (h.mono fun _ hb' => hb' y hy)
  rw [abs_sub_comm] at hgy
  linarith [hb y hy, abs_sub_le (f b y) (g x) (g y)]

theorem convex_uniform (hc : ∀ b : ℝ, 0 < b → ConvexOn ℝ (Ioi 0) (f b))
    (hp : ∀ x : ℝ, 1 < x → Tendsto (fun b => f b x) atTop (𝓝 (g x)))
    {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioi 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, ∀ y ∈ K, |f b y - g y| ≤ ε := by
  choose U hU h using fun x (hx : x ∈ K) => near_point hc hp x (hsub hx) he
  obtain ⟨T, hT⟩ := hK.elim_nhds_subcover' U hU
  have hf : ∀ᶠ b : ℝ in atTop, ∀ z : T, ∀ y ∈ U z.1.1 z.1.2, |f b y - g y| ≤ ε :=
    eventually_all.mpr fun z => h z.1.1 z.1.2
  filter_upwards [hf] with b hb y hy
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hT hy)
  exact hb ⟨z, hz⟩ y hyz

end LJ.Exp.Rescale
