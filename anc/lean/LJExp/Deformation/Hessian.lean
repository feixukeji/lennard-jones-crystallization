import LJExp.Deformation.Profile

/-! # Dependence of the displacement Hessian on the base vector -/

open Filter Set Topology
noncomputable section
namespace LJ.Exp.Deformation
open LJ Low

variable {χ : ℝ → ℝ} {κ : ℝ} {z : Plane}

abbrev Hess := Plane →L[ℝ] Plane →L[ℝ] ℝ
def Hx (χ : ℝ → ℝ) (κ p : ℝ) (x z : Plane) : Hess :=
  fderiv ℝ (fderiv ℝ (profile χ κ p z)) x

lemma partial_smooth {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Plane → Plane → G} {a y : Plane} {n : WithTop ℕ∞}
    (h : ContDiffAt ℝ (n+1) (Function.uncurry f) (a,y)) :
    ContDiffAt ℝ n (Function.uncurry fun b => fderiv ℝ (f b)) (a,y) := by
  let g := fun x : Plane × Plane => f x.1
  have hg : ContDiffAt ℝ (n+1) (Function.uncurry g) ((a,y),y) :=
    h.comp (f := fun x : (Plane × Plane) × Plane => (x.1.1,x.2))
      ((a,y),y) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact hg.fderiv (g := Prod.snd) contDiffAt_snd le_rfl

lemma Hx_smooth (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8) (p : ℝ)
    (hz : z ≠ 0) (x : Plane) :
    ContDiffAt ℝ 2 (Function.uncurry (Hx χ κ p)) (x,z) := by
  have h := smooth_profile hχ hk hk' p hz x
  exact (partial_smooth (n := 2) (partial_smooth (n := 3) h)).comp
    (f := fun t : Plane × Plane => (t.2,t.1)) (x,z) (contDiffAt_snd.prodMk contDiffAt_fst)

private lemma quad_shift (p : ℝ) (z x : Plane) :
    ∃ L : Plane →L[ℝ] ℝ, ∀ y, quad p z (x+y) = quad p z y + L y + quad p z x := by
  let A := pH (p/2) z
  let L : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun y => (bf A x y + bf A y x)/2
      map_add' := by intros; simp only [bf_eq,PiLp.add_apply]; ring
      map_smul' := by intros; simp only [bf_eq,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  refine ⟨L.toContinuousLinearMap,fun y => ?_⟩
  change quad p z _ = _ + (bf A x y + bf A y x)/2 + _
  simp only [A,quad,bf_eq,PiLp.add_apply]
  ring

private lemma quad_Hx (p : ℝ) (z x : Plane) :
    fderiv ℝ (fderiv ℝ (quad p z)) x = fderiv ℝ (fderiv ℝ (quad p z)) 0 := by
  obtain ⟨L,hL⟩ := quad_shift p z x
  have h (y : Plane) : DifferentiableAt ℝ (quad p z) y := by
    unfold quad bf
    fun_prop
  have eq : (fun y => fderiv ℝ (quad p z) (x+y)) = fun y => fderiv ℝ (quad p z) y + L := by
    funext y
    rw [← fderiv_comp_add_left]
    simp only [hL,fderiv_add_const,fderiv_fun_add (h _) L.differentiableAt,L.fderiv]
  have he := congrArg (fun f : Plane → (Plane →L[ℝ] ℝ) => fderiv ℝ f 0) eq
  simpa only [fderiv_comp_add_left,add_zero,fderiv_add_const] using he

private lemma Hx_far (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8) (p : ℝ)
    (hz : z ≠ 0) (hz' : ‖z‖ ≤ 2) {x : Plane} (hx : 1 ≤ ‖x‖) :
    Hx χ κ p x z = fderiv ℝ (fderiv ℝ (quad p z)) 0 := by
  have gt : 2 * (κ * ‖z‖) < ‖x‖ := by nlinarith
  have eq : profile χ κ p z =ᶠ[𝓝 x] quad p z := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds gt)] with y hy
    exact profile_far hχ hk hz hy.le p
  rw [Hx,eq.fderiv.fderiv_eq,quad_Hx]

def annulus : Set Plane := {z | 1/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 3/2}

lemma annulus_ne {z : Plane} (hz : z ∈ annulus) : z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hz.1)

lemma annulus_ball {z : Plane} (h : ‖z‖ = 1) : Metric.closedBall z (1/2) ⊆ annulus := by
  intro y hy
  rw [mem_closedBall_iff_norm] at hy
  obtain ⟨hl,hu⟩ := abs_le.mp ((abs_norm_sub_norm_le y z).trans hy)
  constructor <;> linarith

private lemma Hx_restrict (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8) (p : ℝ)
    (x : Plane) :
    ∃ y ∈ Metric.closedBall (0:Plane) 1, ∀ z ∈ annulus, Hx χ κ p x z = Hx χ κ p y z := by
  rcases le_total ‖x‖ 1 with h|h
  · exact ⟨x,mem_closedBall_zero_iff.mpr h,fun _ _ => rfl⟩
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by
    have h0 := zero_lt_one.trans_le h
    rw [show y = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ h0.ne']
  refine ⟨y,mem_closedBall_zero_iff.mpr hy.le,fun z hz => ?_⟩
  have e {v : Plane} (hv : 1 ≤ ‖v‖) :=
    Hx_far hχ hk hk' p (annulus_ne hz) (by linarith [hz.2]) hv
  rw [e h,e hy.ge]

private lemma uniform_bounds {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : Plane → Plane → G)
    (sm : ∀ x : Plane, ∀ {z}, z ∈ annulus → ContDiffAt ℝ 2 (Function.uncurry F) (x,z))
    (restrict : ∀ x, ∃ y ∈ Metric.closedBall (0:Plane) 1, ∀ z ∈ annulus, F x z = F y z) :
    ∃ C : ℝ, 0 < C ∧ ∀ x z : Plane, ‖z‖ = 1 → ∀ a : Plane, ‖a‖ ≤ 1/2 →
      ‖F x (z+a) - F x z‖ ≤ C * ‖a‖ ∧
      ‖F x (z+a) - F x z - fderiv ℝ (F x) z a‖ ≤ C * ‖a‖^2 := by
  have hc : IsCompact annulus := by
    have he : annulus = Metric.closedBall (0:Plane) (3/2) ∩ {z : Plane | 1/2 ≤ ‖z‖} := by
      ext; simp [annulus,and_comm]
    rw [he]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hc' := (isCompact_closedBall (0:Plane) 1).prod hc
  let D := fun x => fderiv ℝ (F x)
  let E := fun x => fderiv ℝ (D x)
  obtain ⟨B,hB⟩ := hc'.exists_bound_of_continuousOn (f := Function.uncurry D)
    (fun ⟨x,z⟩ hz => (partial_smooth (n := 1) (sm x hz.2)).continuousAt.continuousWithinAt)
  obtain ⟨A,hA⟩ := hc'.exists_bound_of_continuousOn (f := Function.uncurry E)
    (fun ⟨x,z⟩ hz => (partial_smooth (n := 0) (partial_smooth (n := 1)
      (sm x hz.2))).continuousAt.continuousWithinAt)
  let C := |B| + |A| + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun x z hz a ha => ?_⟩
  obtain ⟨y,hy,eq⟩ := restrict x
  have hsub : Metric.closedBall z ‖a‖ ⊆ annulus :=
    (Metric.closedBall_subset_closedBall ha).trans (annulus_ball hz)
  have h0 : z ∈ Metric.closedBall z ‖a‖ := Metric.mem_closedBall_self (norm_nonneg a)
  have h1 : z+a ∈ Metric.closedBall z ‖a‖ := by simp [Metric.mem_closedBall]
  have ev : F x =ᶠ[𝓝 z] F y := by
    filter_upwards [Metric.closedBall_mem_nhds z (by norm_num : (0:ℝ) < 1/2)] with w hw
    exact eq _ (annulus_ball hz hw)
  have df (w) (hw : w ∈ Metric.closedBall z ‖a‖) : ContDiffAt ℝ 2 (F y) w :=
    (sm y (hsub hw)).comp (f := fun v => (y,v)) w (contDiffAt_const.prodMk contDiffAt_id)
  have d (w) (hw : w ∈ Metric.closedBall z ‖a‖) :=
    (df w hw).differentiableAt (by norm_num)
  have d' (w) (hw : w ∈ Metric.closedBall z ‖a‖) :=
    ((df w hw).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have b (w) (hw : w ∈ Metric.closedBall z ‖a‖) : ‖fderiv ℝ (F y) w‖ ≤ C :=
    (hB (y,w) ⟨hy,hsub hw⟩).trans (by unfold C; linarith [le_abs_self B,abs_nonneg A])
  have e (w) (hw : w ∈ Metric.closedBall z ‖a‖) : ‖fderiv ℝ (D y) w‖ ≤ C :=
    (hA (y,w) ⟨hy,hsub hw⟩).trans (by unfold C; linarith [le_abs_self A,abs_nonneg B])
  have cv := convex_closedBall z ‖a‖
  have lip (w) (hw : w ∈ Metric.closedBall z ‖a‖) :
      ‖fderiv ℝ (F y) w - fderiv ℝ (F y) z‖ ≤ C * ‖a‖ :=
    (cv.norm_image_sub_le_of_norm_fderiv_le d' e h0 hw).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hw) hC.le)
  rw [ev.fderiv_eq,ev.eq_of_nhds,show F x (z+a) = F y (z+a) from eq _ (hsub h1)]
  simpa only [add_sub_cancel_left,pow_two,← mul_assoc] using
    And.intro (cv.norm_image_sub_le_of_norm_fderiv_le d b h0 h1)
      (cv.norm_image_sub_le_of_norm_fderiv_le' d lip h0 h1)

theorem Hx_bounds (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8) (p : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x z : Plane, ‖z‖ = 1 → ∀ a : Plane, ‖a‖ ≤ 1/2 →
      let F := Hx χ κ p x
      ‖F (z+a) - F z‖ ≤ C * ‖a‖ ∧
      ‖F (z+a) - F z - fderiv ℝ F z a‖ ≤ C * ‖a‖^2 :=
  uniform_bounds (Hx χ κ p) (fun x _ hz => Hx_smooth hχ hk hk' p (annulus_ne hz) x)
    (Hx_restrict hχ hk hk' p)

end LJ.Exp.Deformation
