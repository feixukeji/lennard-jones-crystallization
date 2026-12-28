import LJExp.Trans
import LJExp.Lower
import LJLocal.GenUpper

/-! # A fixed square is occupied with exponentially high probability

An open neighbourhood of a single finite cluster has strictly negative
grand energy. Place it a unit distance from the walls, so the exterior
field can only improve its weight. This avoids a density-to-area estimate.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Local

variable {m n β μ μ₁ : ℝ}

lemma cluster (hn : 2 < n) (hm : n < m) (hμ : Gen.e m n < μ₁) :
    ∃ (N : ℕ) (x : Fin N → Plane), Function.Injective x ∧ Gen.energy m n x < μ₁ * N := by
  obtain ⟨N, hN, h⟩ := ((eventually_ge_atTop 1).and
    (((Gen.groundStates m n hn hm).2).eventually (gt_mem_nhds hμ))).exists
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : Gen.minEnergy m n N < μ₁ * N := (div_lt_iff₀ hN').mp h
  by_contra hc
  push Not at hc
  apply h1.not_ge
  refine le_csInf ?_ ?_
  · refine ⟨_, fun i => triPoint 1 ((i : ℕ), 0), fun i j e => ?_, rfl⟩
    simpa [Fin.ext_iff] using triPoint_injective one_ne_zero e
  · rintro _ ⟨x, hx, rfl⟩; exact hc N _ hx

lemma cluster_open (hn : 2 < n) (hm : n < m) (hμ : Gen.e m n < μ₁) :
    ∃ (L N : ℕ) (A : Set (Fin N → Plane)) (d : ℝ), MeasurableSet A ∧
      0 < volume A ∧ volume A ≠ ⊤ ∧ 0 < d ∧
      ∀ x ∈ A, (∀ i, ‖x i‖ + 1 ≤ L) ∧ Gen.energy m n x ≤ μ₁ * N - d := by
  obtain ⟨N, x, hi, he⟩ := cluster hn hm hμ
  have hcont : ContinuousAt (Gen.energy m n (N := N)) x := by
    unfold ContinuousAt Gen.energy Gen.V
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j hj => ?_
    have hne : dist (x i) (x j) ≠ 0 := dist_ne_zero.mpr (hi.ne (Finset.mem_Ioi.mp hj).ne)
    have hd : ContinuousAt (fun y : Fin N → Plane => dist (y i) (y j)) x := by fun_prop
    exact ((continuousAt_const.mul (hd.rpow_const (Or.inl hne))).sub
      (continuousAt_const.mul (hd.rpow_const (Or.inl hne)))).div_const _
  let d := (μ₁ * N - Gen.energy m n x) / 2
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨r, hr, hr1⟩ := Metric.mem_nhds_iff.mp (hcont (gt_mem_nhds
    (show Gen.energy m n x < μ₁ * N - d by unfold d; linarith)))
  obtain ⟨L, hL⟩ := exists_nat_ge (‖x‖ + r + 1)
  refine ⟨L, N, Metric.ball x r, d, measurableSet_ball, Metric.measure_ball_pos _ _ hr,
    measure_ball_ne_top, hd, fun y hy => ⟨fun i => ?_, le_of_lt (hr1 hy)⟩⟩
  have h := Metric.mem_ball.mp hy
  rw [dist_eq_norm] at h
  linarith [norm_le_norm_add_norm_sub' y x, norm_le_pi_norm y i]

lemma part_cluster (hn : 2 < n) (hm : n < m) (hμ : Gen.e m n < μ₁) :
    ∃ (L : ℕ) (a d : ℝ), 0 < a ∧ 0 < d ∧
      ∀ β μ : ℝ, 0 ≤ β → μ₁ ≤ μ → ∀ S : Config,
        ENNReal.ofReal (a * Real.exp (d * β)) ≤ partG m n β μ (box L) (S.out (box L)) := by
  obtain ⟨L, N, A, d, hA, hv, hfin, hd, hc⟩ := cluster_open hn hm hμ
  let b := Real.exp (-(volume (box L)).toReal)
  have hv' := ENNReal.toReal_pos hv.ne' hfin
  have hb : 0 < b := Real.exp_pos _
  refine ⟨L, b * (N.factorial : ℝ)⁻¹ * (volume A).toReal, d, by positivity, hd,
    fun β μ hβ hμ' S => ?_⟩
  let ξ := S.out (box L)
  have sub : A ⊆ univ.pi (fun _ : Fin N => box L) := fun x hx i _ =>
    mem_box_of_norm (by linarith [(hc x hx).1 i])
  have point (x) (hx : x ∈ A) : ENNReal.ofReal (Real.exp (d * β)) ≤ gWeight m n β μ ξ x := by
    unfold gWeight
    split
    · have hfield : ∑ i, ∑' y : ξ.1, Gen.V m n (dist (x i) y.1) ≤ 0 := by
        refine Finset.sum_nonpos fun i _ => tsum_nonpos fun y => V_nonpos hn hm ?_
        rw [dist_comm, dist_eq_norm]
        linarith [norm_gt_of_not_mem_box (L := L) (y := y.1) y.2.2,
          norm_sub_norm_le y.1 (x i), (hc x hx).1 i]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      rw [neg_mul, ← mul_neg, mul_comm d]
      refine mul_le_mul_of_nonneg_left ?_ hβ
      linarith [(hc x hx).2, mul_le_mul_of_nonneg_right hμ' (Nat.cast_nonneg (α := ℝ) N)]
    · exact le_top
  have int := (setLIntegral_mono' (μ := volume) hA point).trans (lintegral_mono_set sub)
  rw [setLIntegral_const] at int
  unfold partG poissonInt
  refine le_trans ?_ (mul_le_mul_right (ENNReal.le_tsum N) _)
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right int _) _)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hfin]
  exact le_of_eq (by unfold b; ac_rfl)

def void (L : ℕ) := {S : Config | S.meas (box L) = 0}

lemma void_meas (L : ℕ) : MeasurableSet (void L) :=
  (Config.measurable_meas_set (B := fun _ : Config => box L) measurable_id
    (measurable_snd (measurableSet_box L))) (measurableSet_singleton 0)

lemma void_weight (m n β μ : ℝ) (L : ℕ) (S : Config) :
    poissonInt (box L) (fun _ x => gWeight m n β μ (S.out (box L)) x *
      (void L).indicator 1 ((S.out (box L)).add x)) ≤ 1 := by
  let ξ := S.out (box L)
  have hv : volume (box L) ≠ ⊤ := by rw [volume_box]; exact ENNReal.ofReal_ne_top
  refine le_trans ?_ (poissonInt_one hv).le
  refine poissonInt_mono_ae (measurableSet_box L) fun N => ?_
  filter_upwards with x hx
  change gWeight m n β μ ξ x * (void L).indicator 1 (ξ.add x) ≤ 1
  cases N with
  | zero =>
    rw [gWeight_zero, one_mul]
    simp only [Set.indicator, Pi.one_apply]
    split <;> simp
  | succ N =>
    have he : ξ.add x ∉ void L := by
      change (ξ.add x).meas (box L) ≠ 0
      exact (Config.meas_ne_zero_iff _ _).mpr ⟨x 0, Or.inl ⟨0, rfl⟩, hx 0⟩
    rw [indicator_of_notMem he, mul_zero]
    exact zero_le

theorem void_bound (hn : 2 < n) (hm : n < m) (hμ : Gen.e m n < μ₁) :
    ∃ (L : ℕ) (C d : ℝ), 0 < C ∧ 0 < d ∧
      ∀ β μ : ℝ, 0 ≤ β → μ₁ ≤ μ → ∀ P : Measure Config, IsGibbs m n β μ P →
        P (void L) ≤ ENNReal.ofReal (C * Real.exp (-d * β)) := by
  obtain ⟨L, a, d, ha, hd, h⟩ := part_cluster hn hm hμ
  refine ⟨L, a⁻¹, d, by positivity, hd, fun β μ hβ hμ' P hP => ?_⟩
  have := hP.prob
  rw [← lintegral_indicator_one (void_meas L), hP.dlr (intPt (-(L : ℤ), -(L : ℤ)))
    (2 * L + 1) (by positivity) _ (measurable_one.indicator (void_meas L))]
  refine (lintegral_mono fun S => ?_).trans
    (le_of_eq (by rw [lintegral_const, measure_univ, mul_one]) :
      ∫⁻ _ : Config, ENNReal.ofReal (a⁻¹ * Real.exp (-d * β)) ∂P ≤ _)
  refine (mul_le_mul' (ENNReal.inv_le_inv.mpr (h β μ hβ hμ' S))
    (void_weight m n β μ L S)).trans ?_
  rw [mul_one, ← ENNReal.ofReal_inv_of_pos (by positivity), mul_inv, neg_mul, Real.exp_neg]

end LJ.Exp.Six
