import LJExp.Labels.Dual

/-! # A direction code whose cost is paid by the mean

An entry specifies one bond coordinate and a sign. Add a fixed multiple
of its representing vector whenever the signed error exceeds the
threshold. Each update decreases squared distance to the target. The
test for making an update is affine, so that the very same decrease
holds for the mean of an entire class. Lists store the latest entry first.
-/

open MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels
open LJ LJ.Local

abbrev Port {ι : Type} (K : ι → Prop) := {j : Channel ι // ¬K j.1.1}
abbrev Entry {ι : Type} (K : ι → Prop) := Port K × Bool
abbrev Script {ι : Type} (K : ι → Prop) := List (Entry K)

variable {ι : Type} [Fintype ι] {K : ι → Prop} (g : Mesh K) (δ : ℝ)

def direction (a : Entry K) : DefSpace ι :=
  if a.2 then predictor g a.1.1 else -predictor g a.1.1

lemma direction_norm (a : Entry K) : ‖direction g a‖ ≤ 2 := by
  unfold direction
  split
  · exact pred_norm _ _
  · rw [norm_neg]; exact pred_norm _ _

def estimate : Script K → DefSpace ι
  | [] => 0
  | a :: w => estimate w + δ • direction g a

def large (w : Script K) (a : Entry K) (x : ι → Plane) :=
  4*δ ≤ inner ℝ (direction g a) (residual g x - estimate g δ w)

def Trace : Script K → (ι → Plane) → Prop
  | [], _ => True
  | a :: w, x => Trace w x ∧ large g δ w a x

def Done (w : Script K) (x : ι → Plane) :=
  ∀ j : Port K, |inner ℝ (predictor g j.1) (residual g x - estimate g δ w)| ≤ 4*δ

def Run (w : Script K) (x : ι → Plane) := Trace g δ w x ∧ Done g δ w x

variable {g δ} {x y : ι → Plane} {w : Script K} {a : Entry K}

lemma improve (hδ : 0 < δ) (h : large g δ w a x) :
    ‖residual g x - estimate g δ (a::w)‖^2 + 4*δ^2 ≤
    ‖residual g x - estimate g δ w‖^2 := by
  rw [estimate, ← sub_sub, norm_sub_sq_real, real_inner_smul_right, real_inner_comm,
    norm_smul, Real.norm_of_nonneg hδ.le, mul_pow]
  have hn := pow_le_pow_left₀ (norm_nonneg _) (direction_norm g a) 2
  unfold large at h
  linarith [mul_le_mul_of_nonneg_left h hδ.le, mul_le_mul_of_nonneg_left hn (sq_nonneg δ)]

lemma trace_cost (hδ : 0 < δ) (h : Trace g δ w x) :
    (w.length : ℝ)*(4*δ^2) ≤ ‖residual g x‖^2 := by
  suffices (w.length : ℝ)*(4*δ^2) + ‖residual g x - estimate g δ w‖^2 ≤ ‖residual g x‖^2 from
    (le_add_of_nonneg_right (sq_nonneg _)).trans this
  induction w with
  | nil => simp [estimate]
  | cons a w ih =>
    obtain ⟨h1,h2⟩ := h
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [ih h1, improve hδ h2]

lemma run_exists (g : Mesh K) (hδ : 0 < δ) (x : ι → Plane) : ∃ w, Run g δ w x := by
  have aux (n : ℕ) (w : Script K) (hw : Trace g δ w x)
      (h : ‖residual g x - estimate g δ w‖^2 < n * (4*δ^2)) : ∃ w, Run g δ w x := by
    induction n generalizing w with
    | zero => simp only [Nat.cast_zero, zero_mul] at h; exact absurd h (not_lt.mpr (sq_nonneg _))
    | succ n ih =>
      by_cases he : Done g δ w x
      · exact ⟨w,hw,he⟩
      unfold Done at he
      push Not at he
      obtain ⟨j,hj⟩ := he
      obtain ⟨a,ha⟩ : ∃ a : Entry K, large g δ w a x := by
        rcases lt_abs.mp hj with h1|h1
        · exact ⟨(j,true),h1.le⟩
        · refine ⟨(j,false),?_⟩
          simp only [large,direction,Bool.false_eq_true, ↓reduceIte,inner_neg_left]
          linarith
      rw [Nat.cast_succ] at h
      exact ih (a::w) ⟨hw,ha⟩ (by linarith [improve hδ ha])
  obtain ⟨n,hn⟩ := exists_nat_gt (‖residual g x‖^2/(4*δ^2))
  rw [div_lt_iff₀ (by positivity)] at hn
  exact aux n [] trivial (by simpa only [estimate, sub_zero])

lemma run_edge (hx : Run g δ w x) (hy : Run g δ w y) (hk : ∀ i, K i → y i = x i)
    (z : Flag ι) (hz : ¬ K z.1) : ‖edge g.f y z - edge g.f x z‖ ≤ 16*δ := by
  have hi (i) : |(edge g.f y z - edge g.f x z) i| ≤ 8*δ := by
    have h1 := abs_le.mp (hx.2 ⟨(z,i),hz⟩)
    have h2 := abs_le.mp (hy.2 ⟨(z,i),hz⟩)
    dsimp only at h1 h2
    have h3 := pred_diff g (z,i) hk
    change _ = edge g.f y z i - edge g.f x z i at h3
    rw [PiLp.sub_apply,← h3]
    simp only [inner_sub_right] at h1 h2
    rw [abs_le]
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
  have h0 := abs_le.mp (hi 0)
  have hδ : 0 ≤ δ := by linarith [h0.1,h0.2]
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq_coord]
  have a := pow_le_pow_left₀ (abs_nonneg _) (hi 0) 2
  have b := pow_le_pow_left₀ (abs_nonneg _) (hi 1) 2
  rw [sq_abs] at a b
  linarith [sq_nonneg δ]

lemma large_borel (g : Mesh K) (δ : ℝ) (w : Script K) (a : Entry K) :
    MeasurableSet {x | large g δ w a x} :=
  measurableSet_le measurable_const (continuous_const.inner
    ((residual g).continuous_of_finiteDimensional.sub continuous_const)).measurable

lemma run_borel (g : Mesh K) (δ : ℝ) (w : Script K) : MeasurableSet {x | Run g δ w x} := by
  have h1 : MeasurableSet {x | Trace g δ w x} := by
    induction w with
    | nil => simp [Trace]
    | cons a w ih => exact ih.inter (large_borel _ _ w a)
  apply h1.inter
  change MeasurableSet {x | ∀ j : Port K, |inner ℝ (predictor g j.1) (residual g x - estimate g δ w)| ≤ 4*δ}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le (continuous_const.inner
    ((residual g).continuous_of_finiteDimensional.sub continuous_const)).abs.measurable measurable_const

lemma trace_mean {P : Measure (ι → Plane)} [IsProbabilityMeasure P]
    (hi : Integrable id P) (h : ∀ᵐ x ∂P, Trace g δ w x) :
    Trace g δ w (∫ x, x ∂P) := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    refine ⟨ih (h.mono fun _ hx => hx.1), ?_⟩
    let L := LinearMap.toContinuousLinearMap (residual g)
    have hi' : Integrable (fun x => L x) P := L.integrable_comp hi
    have h2 := (hi'.sub' (integrable_const (estimate g δ w))).const_inner (𝕜 := ℝ) (direction g a)
    have h3 := integral_mono_ae (integrable_const (4*δ)) h2 (h.mono fun _ hx => hx.2)
    rw [integral_const, probReal_univ, one_smul, integral_inner (hi'.sub' (integrable_const _)), integral_sub hi' (integrable_const _),
      integral_const, probReal_univ, one_smul] at h3
    have h4 : (∫ x, L x ∂P) = L (∫ x, x ∂P) := L.integral_comp_comm hi
    rw [h4] at h3
    exact h3

end LJ.Exp.Labels
