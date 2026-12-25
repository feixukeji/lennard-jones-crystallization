import LJLocal.PackingExact
import LJ.Split

/-!
# Gaussian sums and the perimeter of unions of discs

For points `y i` put `B(u) = u ∑_{i,j} exp(-u |y i - y j|²)`.  With `ρ(w) = ∑ exp(-2c |w - y i|²)`,
`B(c) - B(u)` is a multiple of a Gaussian mean over `z` of `∫ (ρ(w) - ρ(w+z))² dw`.  If `ρ` is large
on a set `A` and small off `A ∪ E`, this is at least a multiple of the area of
`{w ∈ A : w + z ∉ A}` minus the area of `E`, and that area is subadditive in `z`.
-/

open MeasureTheory Set Metric
open Real (pi_pos)
open scoped Real

namespace LJ.Perim

open LJ

/-- The Gaussian centred at `p`. -/
noncomputable def ga (α : ℝ) (p w : Plane) : ℝ := Real.exp (-α * ‖w - p‖ ^ 2)

lemma ga_pos (α : ℝ) (p w : Plane) : 0 < ga α p w := Real.exp_pos _

lemma ga_int {α : ℝ} (hα : 0 < α) (p : Plane) :
    Integrable (ga α p) ∧ ∫ w, ga α p w = π / α := by
  constructor
  · exact (integrable_gaussian_plane hα).comp_sub_right p
  · unfold ga
    rw [integral_sub_right_eq_self (fun w : Plane => Real.exp (-α * ‖w‖ ^ 2)) p,
      integral_gaussian_plane hα]

lemma ga_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (p q w : Plane) :
    ga α p w * ga β q w = Real.exp (-(α * β / (α + β)) * ‖p - q‖ ^ 2) *
      ga (α + β) ((α + β)⁻¹ • (α • p + β • q)) w := by
  have h : α + β ≠ 0 := by positivity
  unfold ga
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [Local.norm_sq_coord, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  field_simp
  ring

lemma ga_mul_int {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (p q : Plane) :
    Integrable (fun w => ga α p w * ga β q w) ∧ ∫ w, ga α p w * ga β q w =
      π / (α + β) * Real.exp (-(α * β / (α + β)) * ‖p - q‖ ^ 2) := by
  have h := ga_int (add_pos hα hβ) ((α + β)⁻¹ • (α • p + β • q))
  simp only [ga_mul hα hβ]
  exact ⟨h.1.const_mul _, by rw [integral_const_mul, h.2, mul_comm]⟩

section

variable {N : ℕ} (y : Fin N → Plane)

/-- The smoothed configuration. -/
noncomputable def rho (c : ℝ) (w : Plane) : ℝ := ∑ i, ga (2 * c) (y i) w

/-- `∑ exp(-c |y i - y j + z|²)`. -/
noncomputable def G (c : ℝ) (z : Plane) : ℝ :=
  ∑ i, ∑ j, Real.exp (-c * ‖y i - y j + z‖ ^ 2)

lemma ga_shift (α : ℝ) (p z w : Plane) : ga α p (w + z) = ga α (p - z) w := by
  unfold ga; congr 3; congr 1; abel

lemma sq_int {c : ℝ} (hc : 0 < c) (z : Plane) :
    Integrable (fun w => (rho y c w - rho y c (w + z)) ^ 2) ∧
      ∫ w, (rho y c w - rho y c (w + z)) ^ 2 = π / (2 * c) * (G y c 0 - G y c z) := by
  have h2 : 0 < 2 * c := by positivity
  have e : ∀ w, (rho y c w - rho y c (w + z)) ^ 2 = ∑ i, ∑ j,
      ((ga (2 * c) (y i) w * ga (2 * c) (y j) w - ga (2 * c) (y i) w * ga (2 * c) (y j - z) w) -
        (ga (2 * c) (y i - z) w * ga (2 * c) (y j) w -
          ga (2 * c) (y i - z) w * ga (2 * c) (y j - z) w)) := by
    intro w
    unfold rho
    simp only [ga_shift]
    rw [← Finset.sum_sub_distrib, _root_.sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have J : ∀ p q, Integrable (fun w => ga (2 * c) p w * ga (2 * c) q w) ∧
      ∫ w, ga (2 * c) p w * ga (2 * c) q w = π / (4 * c) * Real.exp (-c * ‖p - q‖ ^ 2) := by
    intro p q
    obtain ⟨h, h'⟩ := ga_mul_int h2 h2 p q
    refine ⟨h, h'.trans ?_⟩
    have e1 : 2 * c * (2 * c) / (2 * c + 2 * c) = c := by field_simp; ring
    rw [e1]; congr 2; ring
  have I : ∀ i j, Integrable (fun w => (ga (2 * c) (y i) w * ga (2 * c) (y j) w -
      ga (2 * c) (y i) w * ga (2 * c) (y j - z) w) - (ga (2 * c) (y i - z) w * ga (2 * c) (y j) w -
          ga (2 * c) (y i - z) w * ga (2 * c) (y j - z) w)) := fun i j =>
    ((J _ _).1.sub (J _ _).1).sub ((J _ _).1.sub (J _ _).1)
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => I i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => I i j]
  have e2 : ∀ i, ∫ w, ∑ j, ((ga (2 * c) (y i) w * ga (2 * c) (y j) w -
      ga (2 * c) (y i) w * ga (2 * c) (y j - z) w) - (ga (2 * c) (y i - z) w * ga (2 * c) (y j) w -
          ga (2 * c) (y i - z) w * ga (2 * c) (y j - z) w)) =
      ∑ j, π / (4 * c) * (2 * Real.exp (-c * ‖y i - y j‖ ^ 2) -
        Real.exp (-c * ‖y i - y j + z‖ ^ 2) - Real.exp (-c * ‖y j - y i + z‖ ^ 2)) := by
    intro i
    rw [integral_finsetSum _ fun j _ => I i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    have g1 : y i - (y j - z) = y i - y j + z := by abel
    have g2 : y i - z - (y j - z) = y i - y j := by abel
    have g3 : ‖y i - z - y j‖ = ‖y j - y i + z‖ := by rw [← norm_neg]; congr 1; abel
    have Js : ∀ p q p' q', Integrable (fun w => ga (2 * c) p w * ga (2 * c) q w -
        ga (2 * c) p' w * ga (2 * c) q' w) := fun p q p' q' => (J p q).1.sub (J p' q').1
    rw [integral_sub (Js _ _ _ _) (Js _ _ _ _),
      integral_sub (J _ _).1 (J _ _).1, integral_sub (J _ _).1 (J _ _).1, (J _ _).2, (J _ _).2,
      (J _ _).2, (J _ _).2, g1, g2, g3]
    ring
  simp only [e2]
  have e3 : ∑ i, ∑ j, Real.exp (-c * ‖y j - y i + z‖ ^ 2) =
      ∑ i, ∑ j, Real.exp (-c * ‖y i - y j + z‖ ^ 2) := Finset.sum_comm
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [e3]
  unfold G
  simp only [add_zero]
  field_simp
  ring

/-! ### The perimeter -/

/-- Area of the part of `A` that leaves `A` under the translation by `z`. -/
noncomputable def P (A : Set Plane) (z : Plane) : ℝ := volume.real (A ∩ {w | w + z ∉ A})

variable {A E : Set Plane} (hA : MeasurableSet A) (hAf : volume A ≠ ⊤)

lemma measurable_add_mem {S : Set Plane} (hS : MeasurableSet S) (z : Plane) :
    MeasurableSet {w | w + z ∈ S} := (measurable_add_const z) hS

lemma volume_add_mem (S : Set Plane) (z : Plane) :
    volume {w | w + z ∈ S} = volume S := measure_preimage_add_right volume z S

include hA hAf in
lemma P_nsmul (z : Plane) (m : ℕ) : P A ((m : ℝ) • z) ≤ m * P A z := by
  induction m with
  | zero =>
    unfold P
    have : A ∩ {w | w + ((0 : ℕ) : ℝ) • z ∉ A} = ∅ := by
      ext w; simp only [Nat.cast_zero, zero_smul, add_zero]
      constructor
      · rintro ⟨h1, h2⟩; exact absurd h1 h2
      · intro h; exact absurd h (notMem_empty _)
    rw [this]; simp
  | succ m ih =>
    have h1 : A ∩ {w | w + ((m + 1 : ℕ) : ℝ) • z ∉ A} ⊆
        (A ∩ {w | w + (m : ℝ) • z ∉ A}) ∪ {w | w + (m : ℝ) • z ∈ A ∩ {w | w + z ∉ A}} := by
      rintro w ⟨hw, hw'⟩
      by_cases h : w + (m : ℝ) • z ∈ A
      · refine Or.inr ⟨h, ?_⟩
        rw [mem_ofPred_eq] at hw' ⊢
        rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc] at hw'
        exact hw'
      · exact Or.inl ⟨hw, h⟩
    have f1 : volume (A ∩ {w | w + (m : ℝ) • z ∉ A}) ≠ ⊤ :=
      ne_top_of_le_ne_top hAf (measure_mono inter_subset_left)
    have f2 : volume {w | w + (m : ℝ) • z ∈ A ∩ {w | w + z ∉ A}} ≠ ⊤ := by
      rw [volume_add_mem]; exact ne_top_of_le_ne_top hAf (measure_mono inter_subset_left)
    unfold P at ih ⊢
    refine (measureReal_mono h1 (measure_union_ne_top f1 f2)).trans ?_
    refine (measureReal_union_le _ _).trans ?_
    have e : volume.real {w | w + (m : ℝ) • z ∈ A ∩ {w | w + z ∉ A}} =
        volume.real (A ∩ {w | w + z ∉ A}) := by
      unfold Measure.real; rw [volume_add_mem]
    rw [e, Nat.cast_succ]
    linarith

include hA hAf in
lemma P_ge (z : Plane) : volume.real A - volume.real (A ∩ {w | w + z ∈ A}) ≤ P A z := by
  have h1 : A ⊆ (A ∩ {w | w + z ∈ A}) ∪ (A ∩ {w | w + z ∉ A}) := fun w hw => by
    by_cases h : w + z ∈ A
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw, h⟩
  have f : ∀ S : Set Plane, volume (A ∩ S) ≠ ⊤ := fun S =>
    ne_top_of_le_ne_top hAf (measure_mono inter_subset_left)
  have := (measureReal_mono (μ := volume) h1 (measure_union_ne_top (f _) (f _))).trans
    (measureReal_union_le _ _)
  unfold P
  linarith

lemma overlap_le (S : Finset (Fin N)) (z : Plane) :
    volume.real ((⋃ i ∈ S, closedBall (y i) 1) ∩ {w | w + z ∈ ⋃ i ∈ S, closedBall (y i) 1}) ≤
      π * Real.exp 4 * G y 1 z := by
  classical
  have h1 : (⋃ i ∈ S, closedBall (y i) 1) ∩ {w | w + z ∈ ⋃ i ∈ S, closedBall (y i) 1} ⊆
      ⋃ q ∈ (Finset.univ : Finset (Fin N × Fin N)),
        closedBall (y q.1) 1 ∩ {w | w + z ∈ closedBall (y q.2) 1} := by
    rintro w ⟨hw, hw'⟩
    rw [mem_ofPred_eq] at hw'
    simp only [mem_iUnion] at hw hw' ⊢
    obtain ⟨i, -, hi⟩ := hw
    obtain ⟨j, -, hj⟩ := hw'
    exact ⟨(i, j), Finset.mem_univ _, hi, hj⟩
  have f : ∀ q : Fin N × Fin N,
      volume (closedBall (y q.1) 1 ∩ {w | w + z ∈ closedBall (y q.2) 1}) ≠ ⊤ := fun q =>
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono inter_subset_left)
  refine (measureReal_mono h1 (measure_biUnion_ne_top (Finset.finite_toSet _) fun q _ => f q)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  unfold G
  rw [← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  dsimp only
  rw [mul_assoc, ← Real.exp_add]
  by_cases hne : (closedBall (y i) 1 ∩ {w | w + z ∈ closedBall (y j) 1}).Nonempty
  · obtain ⟨w, hw1, hw2⟩ := hne
    rw [mem_closedBall, dist_eq_norm] at hw1
    rw [mem_ofPred_eq, mem_closedBall, dist_eq_norm] at hw2
    have h2 : ‖y i - y j + z‖ ≤ 2 := by
      have : y i - y j + z = (w + z - y j) - (w - y i) := by abel
      rw [this]; exact (norm_sub_le _ _).trans (by linarith)
    have h3 : volume.real (closedBall (y i) 1 ∩ {w | w + z ∈ closedBall (y j) 1}) ≤ π := by
      refine (measureReal_mono inter_subset_left measure_closedBall_lt_top.ne).trans (le_of_eq ?_)
      have := Local.volume_ball_plane (y i) zero_le_one
      rw [one_pow, mul_one] at this
      rw [← this]
      unfold Measure.real
      rw [Measure.addHaar_closedBall_eq_addHaar_ball]
    refine h3.trans (le_mul_of_one_le_right pi_pos.le (Real.one_le_exp ?_))
    nlinarith [norm_nonneg (y i - y j + z)]
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp only [measureReal_empty]
    positivity

include hA in
/-- If `ρ ≥ 2h` on `A` and `ρ ≤ h` off `A ∪ E`. -/
lemma sq_ge {c : ℝ} (hc : 0 < c) (hE : MeasurableSet E) (hAf : volume A ≠ ⊤) (hEf : volume E ≠ ⊤)
    {h : ℝ} (hh : 0 ≤ h) (h1 : ∀ w ∈ A, 2 * h ≤ rho y c w)
    (h2 : ∀ w, w ∉ A → w ∉ E → rho y c w ≤ h) (z : Plane) :
    h ^ 2 * (P A z - volume.real E) ≤ π / (2 * c) * (G y c 0 - G y c z) := by
  obtain ⟨i1, i2⟩ := sq_int y hc z
  rw [← i2]
  set S := A ∩ {w | w + z ∉ A} ∩ {w | w + z ∉ E} with hS
  have mS : MeasurableSet S :=
    (hA.inter (measurable_add_mem hA z).compl).inter (measurable_add_mem hE z).compl
  have fS : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top hAf (measure_mono (inter_subset_left.trans inter_subset_left))
  have hsub : A ∩ {w | w + z ∉ A} ⊆ S ∪ {w | w + z ∈ E} := fun w hw => by
    by_cases h : w + z ∈ E
    · exact Or.inr h
    · exact Or.inl ⟨hw, h⟩
  have fE : volume {w | w + z ∈ E} ≠ ⊤ := by rw [volume_add_mem]; exact hEf
  have h3 : P A z - volume.real E ≤ volume.real S := by
    have h4 := (measureReal_mono (μ := volume) hsub (measure_union_ne_top fS fE)).trans
      (measureReal_union_le _ _)
    have e : volume.real {w | w + z ∈ E} = volume.real E := by
      unfold Measure.real; rw [volume_add_mem]
    rw [e] at h4
    unfold P; linarith
  refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg h)).trans ?_
  have h5 : h ^ 2 * volume.real S = ∫ _ in S, h ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [h5]
  refine le_trans ?_ (setIntegral_le_integral (s := S) i1 (Filter.Eventually.of_forall fun w => sq_nonneg _))
  refine setIntegral_mono_on (integrableOn_const fS) i1.integrableOn mS fun w hw => ?_
  have g1 := h1 w hw.1.1
  have g2 := h2 _ hw.1.2 hw.2
  exact pow_le_pow_left₀ hh (by linarith) 2

lemma G_mean {c v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    Integrable (fun z => ga v 0 z * G y c z) ∧
      ∫ z, ga v 0 z * G y c z = π / (v + c) * G y (v * c / (v + c)) 0 := by
  have e : ∀ z, ga v 0 z * G y c z = ∑ i, ∑ j, ga v 0 z * ga c (y j - y i) z := by
    intro z
    unfold G
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    unfold ga
    congr 3; congr 1; abel
  have I : ∀ i j, Integrable (fun z => ga v 0 z * ga c (y j - y i) z) := fun i j =>
    (ga_mul_int hv hc _ _).1
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => I i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => I i j]
  unfold G
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => I i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(ga_mul_int hv hc _ _).2, zero_sub, neg_sub, add_zero]

lemma G_mean_smul {v : ℝ} (hv : 0 < v) {m : ℝ} (hm : 0 < m) :
    Integrable (fun z => ga v 0 z * G y 1 (m • z)) ∧
      ∫ z, ga v 0 z * G y 1 (m • z) ≤ π / m ^ 2 * (N : ℝ) ^ 2 := by
  have hm2 : 0 < m ^ 2 := by positivity
  have e : ∀ z, ga v 0 z * G y 1 (m • z) =
      ∑ i, ∑ j, ga v 0 z * ga (m ^ 2) (m⁻¹ • (y j - y i)) z := by
    intro z
    unfold G
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    unfold ga
    have h1 : y i - y j + m • z = m • (z - m⁻¹ • (y j - y i)) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hm.ne', one_smul]; abel
    rw [h1, norm_smul, Real.norm_of_nonneg hm.le]
    congr 1; ring
  have I : ∀ i j, Integrable (fun z => ga v 0 z * ga (m ^ 2) (m⁻¹ • (y j - y i)) z) := fun i j =>
    (ga_mul_int hv hm2 _ _).1
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => I i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => I i j]
  have h : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      ∫ z, ∑ j, ga v 0 z * ga (m ^ 2) (m⁻¹ • (y j - y i)) z ≤ N * (π / m ^ 2) := by
    intro i _
    rw [integral_finsetSum _ fun j _ => I i j]
    refine (Finset.sum_le_card_nsmul _ _ (π / m ^ 2) fun j _ => ?_).trans (by simp)
    rw [(ga_mul_int hv hm2 _ _).2]
    have h1 : π / (v + m ^ 2) ≤ π / m ^ 2 :=
      div_le_div_of_nonneg_left pi_pos.le hm2 (by linarith)
    refine (mul_le_of_le_one_right (by positivity) ?_).trans h1
    refine Real.exp_le_one_iff.mpr ?_
    have : 0 ≤ v * m ^ 2 / (v + m ^ 2) * ‖(0 : Plane) - m⁻¹ • (y j - y i)‖ ^ 2 := by positivity
    linarith
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- `u ∑ exp(-u |y i - y j|²)`. -/
noncomputable def Bs (u : ℝ) : ℝ := u * ∑ i, ∑ j, Real.exp (-u * ‖y i - y j‖ ^ 2)

lemma G_zero (u : ℝ) : u * G y u 0 = Bs y u := by unfold G Bs; simp only [add_zero]

/-- The main inequality. -/
theorem main {c v : ℝ} (hc : 0 < c) (hv : 0 < v) (S : Finset (Fin N)) (hE : MeasurableSet E)
    (hEf : volume E ≠ ⊤) {h : ℝ} (hh : 0 ≤ h)
    (h1 : ∀ w ∈ ⋃ i ∈ S, closedBall (y i) 1, 2 * h ≤ rho y c w)
    (h2 : ∀ w, w ∉ ⋃ i ∈ S, closedBall (y i) 1 → w ∉ E → rho y c w ≤ h) {m : ℕ} (hm : 1 ≤ m) :
    h ^ 2 * ((volume.real (⋃ i ∈ S, closedBall (y i) 1) -
        π * Real.exp 4 * (v / (m : ℝ) ^ 2 * (N : ℝ) ^ 2)) / m - volume.real E) ≤
      π / (2 * c ^ 2) * (Bs y c - Bs y (v * c / (v + c))) := by
  set A := ⋃ i ∈ S, closedBall (y i) 1 with hAd
  have hA : MeasurableSet A :=
    Finset.measurableSet_biUnion _ fun i _ => measurableSet_closedBall
  have hAf : volume A ≠ ⊤ :=
    measure_biUnion_ne_top (Finset.finite_toSet _) fun i _ => measure_closedBall_lt_top.ne
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  -- pointwise inequality
  have key : ∀ z, h ^ 2 * (volume.real A / m - volume.real E) -
      h ^ 2 * (π * Real.exp 4) / m * G y 1 ((m : ℝ) • z) ≤
        π / (2 * c) * G y c 0 - π / (2 * c) * G y c z := by
    intro z
    have k1 := sq_ge y hA hc hE hAf hEf hh h1 h2 z
    have k2 := P_nsmul hA hAf z m
    have k3 := P_ge hA hAf ((m : ℝ) • z)
    have k4 := overlap_le y S ((m : ℝ) • z)
    rw [← hAd] at k4
    have k5 : (volume.real A - π * Real.exp 4 * G y 1 ((m : ℝ) • z)) / m ≤ P A z := by
      rw [div_le_iff₀ hm0]; linarith
    have k6 := mul_le_mul_of_nonneg_left (sub_le_sub_right k5 (volume.real E)) (sq_nonneg h)
    rw [← mul_sub]
    refine le_trans (le_of_eq ?_) (k6.trans k1)
    ring
  -- integrate against the Gaussian
  obtain ⟨a1, a2⟩ := ga_int hv (0 : Plane)
  obtain ⟨b1, b2⟩ := G_mean y hc hv
  obtain ⟨d1, d2⟩ := G_mean_smul y hv hm0
  set K1 := h ^ 2 * (volume.real A / m - volume.real E) with hK1
  set K2 := h ^ 2 * (π * Real.exp 4) / m with hK2
  have hK2' : 0 ≤ K2 := by positivity
  have h3 : ∫ z, (K1 * ga v 0 z - K2 * (ga v 0 z * G y 1 ((m : ℝ) • z))) ≤
      ∫ z, (π / (2 * c) * G y c 0 * ga v 0 z - π / (2 * c) * (ga v 0 z * G y c z)) := by
    refine integral_mono ((a1.const_mul _).sub (d1.const_mul _))
      ((a1.const_mul _).sub (b1.const_mul _)) fun z => ?_
    have := mul_le_mul_of_nonneg_left (key z) (ga_pos v 0 z).le
    dsimp only
    linarith
  rw [integral_sub (a1.const_mul _) (d1.const_mul _), integral_sub (a1.const_mul _) (b1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, a2, b2] at h3
  have h4 := mul_le_mul_of_nonneg_left d2 hK2'
  have h5 : K1 * (π / v) - K2 * (π / (m : ℝ) ^ 2 * (N : ℝ) ^ 2) ≤
      π / (2 * c) * G y c 0 * (π / v) - π / (2 * c) * (π / (v + c) * G y (v * c / (v + c)) 0) := by
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ v / π by positivity)
  rw [← G_zero, ← G_zero]
  refine le_trans (le_of_eq ?_) (h6.trans (le_of_eq ?_))
  · rw [hK1, hK2]
    field_simp
    try ring
  · field_simp
    try ring

end

end LJ.Perim
