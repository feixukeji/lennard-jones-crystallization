import LJExp.Atlas.Transfer

/-! # From the physical energy to the centred intrinsic expectation -/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Gap Vibration
open Labels (Stars Locked)
open LJ.Exp.Euclidean (Vec pack dim potential prob SmoothEnergy value)

variable {J : Type} [Fintype J] {N M : ℕ} {Y : Fin N → Plane} {P K : Fin N → Prop}
  {q n ℓ m κ β t c b R B D A : ℝ} {χ : ℝ → ℝ} {L : Response}

set_option maxHeartbeats 1000000 in
theorem compare (hn : 2 < n) (hl : 0 < ℓ) (ht : 0 < t) (hB : 0 < B)
    (hD : B * multiplier n ≤ D) (ha : A ≤ D)
    (h : uniform (Wz m n χ κ β) n ℓ B)
    (hx : Expansion (Wz m n χ κ β) n ℓ A L)
    (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8) (hβ : 0 < β)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖Gen.resc ℓ Y i-Gen.resc ℓ Y j‖)
    (hq : q ≤ 1/10000) (hp : ∀ i, ¬K i → ¬P i) (hb : Buffered P (Gen.resc ℓ Y))
    (hb' : Buffered K (Gen.resc ℓ Y))
    (hM : ∀ i j, 20 * length (Gen.resc ℓ Y) i j ≤ M)
    (hr : ∀ i j, length (Gen.resc ℓ Y) i j ≤ R) (hR : 0 ≤ R)
    (hpin : ∃ i, K i)
    (s : Stars P q (Gen.resc ℓ Y)) (T : (J → Plane) →L[ℝ] (Fin N → Plane))
    (hT : Function.Injective T) (hlock : ∀ x, Locked K (T x))
    (h₀ : 0 < b) (h₁ : 0 < c) :
    let y := Gen.resc ℓ Y
    let W := Wz m n χ κ β
    let F := model m n χ κ β ℓ M s T
    let G := actual m n χ κ β Y s T
    ContDiff ℝ 2 F → ContDiff ℝ 2 G →
    SmoothEnergy (Euclidean.lift (potential F t)) → SmoothEnergy (Euclidean.lift (potential G t)) →
    (∀ x, 0 ≤ F x) → (∀ x, 0 ≤ G x) →
    (∀ x w, b*Intrinsic.gradient s (T w) ≤ F (x+w)+F (x-w)-2*F x) →
    (∀ x w, c*shortSq y (physical s (T w)) ≤ G (x+w)+G (x-w)-2*G x) →
    value G t ≤ value F t - (∫ x, first s W ℓ L M (pulled T x) ∂prob (potential F t)) +
      transferCost s K n ℓ B D c b (logScale R) M := by
  intro y W F G cf cg sf sg pf pg gf gg
  let ε := stepPrice c n
  have he : 0 < ε := stepPrice_pos h₁ n
  have hd := hB.trans_le ((le_mul_of_one_le_right hB.le (multiplier_one hn)).trans hD)
  have hlog := logScale_pos hR
  have mf := Euclidean.potential_moments cf.continuous pf (fun x w =>
    (mul_nonneg h₀.le (Intrinsic.gradient_nn s _)).trans (gf x w)) ht
  have mg := Euclidean.potential_moments cg.continuous pg (fun x w =>
    (mul_nonneg h₁.le (shortSq_nn y _)).trans (gg x w)) ht
  have hpt (w) (i) : ‖pulled T w i‖^2 ≤ logScale R * physicalMetric s (pulled T) w :=
    physical_point s hs hb' (hlock _) hpin hr i
  have hh (w) (i) := intrinsic_point s hs hb' hp (hlock w) hpin hr i
  have meas := measured s ht h₀ cf.continuous pf mf sf gf (mul_pos (by norm_num) hlog) hh
  have forces := h.forces hl
  obtain ⟨U,Z,iZ,hZ,hU⟩ := physical_trace s hn h₀ ht sf mf gf forces hB.le hT hlog.le hpt K M h₁
  have hE := expense_mean (U := fun x => pulled T x) s hd he hl meas K n M
  let Q := fun w => c*physicalMetric s (pulled T) w
  have hlo (x w : Vec (dim J)) (r : ℝ) : Q w*r^2 ≤ Euclidean.lift G (x+r • w)+
      Euclidean.lift G (x-r • w)-2*Euclidean.lift G x := by
    have h₃ := gg ((pack J).symm x) ((pack J).symm (r • w))
    simp only [Euclidean.lift,Function.comp_apply,map_add,map_sub]
    refine le_trans (le_of_eq ?_) h₃
    change c*physicalMetric s (pulled T) w*r^2 = c*physicalMetric s (pulled T) (r • w)
    rw [metric_scale]; ring
  have iw := first_integrable s hl hx forces M meas
  refine (integrate_transfer cf pf cg pg ht mf mg sf sg Q hlo ((1/12:ℝ) • U)
    iw (hE.int.fun_add (iZ.div_const 12)) ?_).trans ?_
  swap
  · rw [integral_add hE.int (iZ.div_const 12),integral_div]
    exact add_le_add le_rfl (add_le_add hE.le (div_le_div_of_nonneg_right hZ (by norm_num)))
  intro x w
  have ej := joint_bound hn hl he hB hD ha h hx hχ hk hk' hβ hs hq hp hb hb' hM s T hlock x w
  have eu := (abs_le.mp (hU x w)).1
  have hn' : 0 ≤ physicalMetric s (pulled T) w := shortSq_nn _ _
  have eh : ε*multiplier n/2*formCost n ≤ c/4 := stepPrice_le h₁ n
  change tangent (Euclidean.lift F) x w - tangent (Euclidean.lift G) x w +
      first s W ℓ L M (pulled T x) + responseSum s K (pulled T) M W ℓ x w/12 ≤
      expense s K n ℓ D ε M (pulled T x) + ε*multiplier n/2*formCost n*physicalMetric s (pulled T) w at ej
  rw [smul_apply,smul_eq_mul]
  unfold W at ej
  unfold Q
  linarith only [ej,eu,mul_le_mul_of_nonneg_right eh hn',mul_nonneg h₁.le hn']

lemma model_smooth {I : Type} [Fintype I] {y : I → Plane} {P : I → Prop}
    (s : Stars P q y) (T : (J → Plane) →L[ℝ] (I → Plane))
    (m n : ℝ) (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8) (hb : 0 < β)
    (hl : 0 < ℓ) (M : ℕ) : ContDiff ℝ 2 (model m n χ κ β ℓ M s T) := by
  unfold model Intrinsic.energy
  refine contDiff_const.mul (ContDiff.sum fun z _ => ContDiff.sum fun v _ => ?_)
  simp_rw [← differenceMap_apply]
  exact (Euclidean.smooth_bond m n hχ hk hk' hb (Low.triPoint_ne_zero hl v.2)).comp
    ((differenceMap s z v.1).comp T).contDiff

lemma actual_smooth {y : Fin N → Plane} (s : Stars P q y)
    (T : (J → Plane) →L[ℝ] (Fin N → Plane))
    (m n : ℝ) (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8) (hb : 0 < β)
    (hy : Function.Injective Y) : ContDiff ℝ 2 (actual m n χ κ β Y s T) :=
  Euclidean.smooth_vibration m n hχ hk hk' hb hy ((place s).comp T)

end LJ.Exp.Atlas
