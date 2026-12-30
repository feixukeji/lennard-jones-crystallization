import LJExp.Finite.Exact.Cell

/-! # Averaging the lost attraction at a period seam

The calculation is pointwise on a labelled configuration. A particular
representative of each pair survives both the change of fundamental
domain and the removal of noncentral images. All other images, including
self-images, enter with the probability of a cut in reduced coordinates.
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site)
open Local (perShift)

variable {m n u a s : ℝ} {N : ℕ} {b₁ b₂ g h : Site}

abbrev Bonds (N : ℕ) := Fin N × (Fin N × Site)

def bond (m n : ℝ) (b₁ b₂ : Site) (x : Fin N → Plane) (p : Bonds N) :=
  x p.1 - lift m n b₁ b₂ x p.2

def seam (m n : ℝ) (b₁ b₂ g h : Site) (x : Fin N → Plane) (p : Bonds N) (s : ℝ) :=
  let T := coords (Gen.spacing m n) g h
  attraction m n (bond m n b₁ b₂ x p) *
    splitCost 1 (T (x p.1)) (T (lift m n b₁ b₂ x p.2)) s

lemma potential_seq (hn : 2 < n) (hm : n < m) (hd : Low.dt b₁ b₂ ≠ 0) (x : Fin N → Plane) :
    Summable (fun p => Gen.V m n ‖bond m n b₁ b₂ x p‖) ∧
    perE m n b₁ b₂ x = 1/2 * ∑' p, Gen.V m n ‖bond m n b₁ b₂ x p‖ := by
  let f := fun p => Gen.V m n ‖bond m n b₁ b₂ x p‖
  have hs (i j) : Summable (fun z => f (i,j,z)) := by
    refine ((Low.summable_V (m := m) hn hm (Gen.spacing_pos hn hm)
      (x i-x j)).comp_injective (Local.perShift_injective hd)).congr ?_
    intro z; simp only [f,bond,lift,Function.comp_apply,sub_add_eq_sub_sub]
  have h₁ (i) : Summable (fun p => f (i,p)) :=
    (Low.hasSum_fin_prod (G := fun p => f (i,p)) (fun j => (hs i j).hasSum)).summable
  have h₂ := Low.hasSum_fin_prod (G := f) (fun i => (h₁ i).hasSum)
  refine ⟨h₂.summable,?_⟩
  rw [perE_all hn hm,h₂.tsum_eq]; rfl

lemma seam_bound (m n : ℝ) (b₁ b₂ g h : Site) (x : Fin N → Plane) (p : Bonds N) (s : ℝ) :
    0 ≤ seam m n b₁ b₂ g h x p s ∧
    seam m n b₁ b₂ g h x p s ≤ |Gen.V m n ‖bond m n b₁ b₂ x p‖| := by
  unfold seam splitCost attraction
  dsimp only
  split
  · simp
  rw [mul_one]
  exact ⟨le_max_left _ _,max_le (abs_nonneg _) (neg_le_abs _)⟩

lemma seam_mean (hn : 2 < n) (hm : n < m) (hd : Low.dt b₁ b₂ ≠ 0)
    (x : Fin N → Plane)
    (hl : ∀ x y, ‖coords (Gen.spacing m n) g h x - coords (Gen.spacing m n) g h y‖ ≤
      4*‖x-y‖/u)
    (hp : Summable (fun p => penaltyTerm m n u (bond m n b₁ b₂ x p))) :
    IntegrableOn (fun s => ∑' p, seam m n b₁ b₂ g h x p s) (Ico (0:ℝ) 1) ∧
    (∫ s in Ico (0:ℝ) 1, ∑' p, seam m n b₁ b₂ g h x p s) ≤
      4 * ∑' p, penaltyTerm m n u (bond m n b₁ b₂ x p) := by
  let F := seam m n b₁ b₂ g h x
  let V := fun p => |Gen.V m n ‖bond m n b₁ b₂ x p‖|
  let P := fun p => penaltyTerm m n u (bond m n b₁ b₂ x p)
  have hv : Summable V := (potential_seq hn hm hd x).1.abs
  have hs (s) : Summable (fun p => F p s) :=
    Summable.of_nonneg_of_le (fun _ => (seam_bound ..).1) (fun _ => (seam_bound ..).2) hv
  have hi (p) : IntegrableOn (F p) (Ico 0 1) := (integrable_split _ _ _).const_mul _
  have h₁ (p) : (∫ s in Ico (0:ℝ) 1, F p s) ≤ 4*P p := by
    unfold F seam
    dsimp only
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (split_mean one_pos _ _) (le_max_left _ _)).trans ?_
    unfold P penaltyTerm
    rw [mul_left_comm (4:ℝ)]
    refine mul_le_mul_of_nonneg_left (min_scale (by norm_num) ?_) (le_max_left _ _)
    unfold bond
    rw [div_one]
    have h₁ := mul_le_mul_of_nonneg_left (hl (x p.1) (lift m n b₁ b₂ x p.2))
      (show (0:ℝ) ≤ 2 by norm_num)
    exact h₁.trans_eq (by ring)
  have hn₀ (p s) : 0 ≤ F p s := (seam_bound ..).1
  have h₂ : Summable (fun p => ∫ s in Ico (0:ℝ) 1, F p s) :=
    Summable.of_nonneg_of_le (fun p => integral_nonneg (hn₀ p)) h₁ (hp.mul_left _)
  constructor
  · have hF : Measurable fun s => ∑' p, F p s := by
      refine Low.measurable_tsum_real (f := F) (fun p => ?_) hs
      unfold F seam splitCost
      dsimp only
      refine measurable_const.mul (Measurable.ite (measurableSet_eq_fun ?_ ?_)
        measurable_const measurable_const) <;> unfold grid <;> fun_prop
    refine (integrableOn_const (C := ∑' p, V p) measure_Ico_lt_top.ne).mono'
      hF.aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [Real.norm_of_nonneg (tsum_nonneg fun p => hn₀ p s)]
    exact (hs s).tsum_le_tsum (fun _ => (seam_bound ..).2) hv
  · have h₃ : Summable (fun p => ∫ s in Ico (0:ℝ) 1, ‖F p s‖) := by
      simp only [Real.norm_of_nonneg (hn₀ _ _)]; exact h₂
    rw [← integral_tsum_of_summable_integral_norm hi h₃,← tsum_mul_left]
    exact h₂.tsum_le_tsum h₁ (hp.mul_left _)

lemma same_wind (ha : 0 < a) (hd : Low.dt g h ≠ 0) (he : periods g h = periods b₁ b₂)
    (hd' : Low.dt b₁ b₂ ≠ 0) (x y : Plane) (s : ℝ) :
    ∃! z, winding a g h s x = winding a g h s (y + triPoint a (perShift b₁ b₂ z)) := by
  let w := winding a g h s
  have h₁ : perShift g h (w x-w y) ∈ periods b₁ b₂ := by
    rw [← he]; exact mem_periods.mpr ⟨_,rfl⟩
  obtain ⟨z,hz⟩ := mem_periods.mp h₁
  refine ⟨z,?_,?_⟩
  · dsimp only; rw [hz,wind_add ha hd]; unfold w; abel
  intro t ht
  have h₂ : perShift b₁ b₂ t ∈ periods g h := by rw [he]; exact mem_periods.mpr ⟨_,rfl⟩
  obtain ⟨v,hv⟩ := mem_periods.mp h₂
  rw [← hv,wind_add ha hd] at ht
  apply Local.perShift_injective hd'
  rw [hz,← hv,show v = w x-w y by unfold w; rw [ht]; abel]

private lemma sum_bonds (F : Bonds N → ℝ) (hs : Summable F) :
    ∑' p, F p = ∑ i, ∑ j, ∑' z, F (i,j,z) := by
  have h (i j : Fin N) : Summable (fun z => F (i,j,z)) :=
    hs.comp_injective (fun _ _ e => congrArg (fun p : Bonds N => p.2.2) e)
  have h₁ i := Low.hasSum_fin_prod (G := fun p => F (i,p)) (fun j => (h i j).hasSum)
  exact (Low.hasSum_fin_prod (G := F) h₁).tsum_eq

lemma seam_energy (hn : 2 < n) (hm : n < m) (hd : Low.dt g h ≠ 0)
    (he : periods g h = periods b₁ b₂) (hd' : Low.dt b₁ b₂ ≠ 0)
    (hu : 1 ≤ u) (x : Fin N → Plane)
    (hp : Summable (fun p => penaltyTerm m n u (bond m n b₁ b₂ x p))) (s : ℝ) :
    let y := wrap (Gen.spacing m n) g h s ∘ x
    Gen.energy m n y + gridLoss m n u y ≤ perE m n b₁ b₂ x +
      (∑' p, seam m n b₁ b₂ g h x p s)/2 + ∑' p, penaltyTerm m n u (bond m n b₁ b₂ x p) := by
  intro y
  have ha := Gen.spacing_pos hn hm
  have hu₀ := zero_lt_one.trans_le hu
  let V := fun p => Gen.V m n ‖bond m n b₁ b₂ x p‖
  let F := fun p => seam m n b₁ b₂ g h x p s
  let P := fun p => penaltyTerm m n u (bond m n b₁ b₂ x p)
  let H := fun p => V p + F p + 2*P p
  have hP p : 0 ≤ P p := mul_nonneg (le_max_left _ _) (by positivity)
  obtain ⟨hv,hv'⟩ := potential_seq hn hm hd' x
  have hf : Summable F := Summable.of_nonneg_of_le (fun _ => (seam_bound ..).1)
    (fun _ => (seam_bound ..).2) hv.abs
  have hh : Summable H := (hv.add hf).add (hp.mul_left _)
  have h₁ (i j : Fin N) :
      Gen.V m n ‖y i-y j‖ + 2*penaltyTerm m n u (y i-y j) ≤ ∑' z, H (i,j,z) := by
    obtain ⟨z,hz,hunique⟩ := same_wind ha hd he hd' (x i) (x j) s
    have hsub : Summable (fun z => H (i,j,z)) :=
      hh.comp_injective (fun _ _ e => congrArg (fun p : Bonds N => p.2.2) e)
    have hz' : y i-y j = bond m n b₁ b₂ x (i,j,z) := by
      have hmem : perShift b₁ b₂ z ∈ periods g h := by rw [he]; exact mem_periods.mpr ⟨_,rfl⟩
      unfold y bond lift
      simp only [Function.comp_apply]
      rw [← wrap_add ha hd s (x j) _ hmem,wrap,wrap,hz,sub_sub_sub_cancel_right]
    rw [hz',← tsum_ite_eq z (fun _ : Site => Gen.V m n ‖bond m n b₁ b₂ x (i,j,z)‖ +
      2*penaltyTerm m n u (bond m n b₁ b₂ x (i,j,z)))]
    refine Summable.tsum_le_tsum (fun v => ?_) (summable_of_ne_finset_zero (s := {z})
      fun v hv => by simp only [Finset.mem_singleton] at hv; rw [ite_eq_right hv]) hsub
    by_cases heq : v = z
    · subst v
      simp only [ite_true,H,V,P]
      exact add_le_add (le_add_of_nonneg_right (seam_bound ..).1) le_rfl
    have hv₀ : winding (Gen.spacing m n) g h s (x i) ≠
        winding (Gen.spacing m n) g h s (lift m n b₁ b₂ x (j,v)) :=
      fun e => heq (hunique _ e)
    rw [ite_eq_right heq]
    refine add_nonneg ?_ (mul_nonneg (by norm_num) (hP _))
    change 0 ≤ V (i,j,v) + attraction m n (bond m n b₁ b₂ x (i,j,v)) *
      (if winding (Gen.spacing m n) g h s (x i) =
        winding (Gen.spacing m n) g h s (lift m n b₁ b₂ x (j,v)) then (0:ℝ) else 1)
    rw [ite_eq_right hv₀,mul_one]
    rw [add_comm]; exact neg_le_iff_add_nonneg.mp (le_max_right _ _)
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h₁ i j
  rw [← sum_bonds H hh] at h₂
  have h₃ : ∑' p, H p = (∑' p, V p) + (∑' p, F p) + 2*∑' p, P p := by
    unfold H; rw [(hv.add hf).tsum_add (hp.mul_left _),hv.tsum_add hf,tsum_mul_left]
  rw [h₃] at h₂
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h₂
  rw [← Low.HF_energy hn hm,hv']
  refine (add_le_add le_rfl (gridLoss_le_penalty m n hu y)).trans ?_
  unfold Low.HF LJ.Exp.Finite.penalty
  unfold V F P at h₂
  unfold penaltyTerm at h₂ ⊢
  linarith only [h₂]

end LJ.Exp.Finite.Exact
