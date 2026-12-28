import LJExp.Finite.Linear

/-!
# Rewarded partition functions and restriction to a low-energy band

`TwoTemps` includes the static cost of a failed hexagon and both bounds
on the shifted log partition function. It gives an absolute comparison at
the scale `E + 1/β` and an exponentially small tail even after a reward.
At smaller geometric errors it suffices to compare the integral over
`U - c ≤ L N/β`, `H > N E`. The denominator can be the ordinary partition
function; using a restricted denominator only strengthens the hypothesis.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LJ.Exp.Finite

open Low (Ens LZ)
open LowStatement (confs partition)

variable {N : ℕ} {β θ θ₀ A C E e c L : ℝ} {Λ : Set Plane}
  {U H : (Fin N → Plane) → ℝ}

structure TwoTemps (β θ₀ A E c : ℝ) (Λ : Set Plane) {N : ℕ}
    (U H : (Fin N → Plane) → ℝ) : Prop where
  ens : Ens Λ U c
  hb : 0 < β
  ht : 0 < θ₀
  ha : 0 < A
  he : 0 ≤ E
  meas : Measurable H
  bounds : ∀ x, 0 ≤ H x ∧ H x ≤ N
  gap : ∀ᵐ x ∂volume.restrict (confs Λ N), 4 * θ₀ * H x ≤ U x - c
  lower : -(N * Real.log β) - A * (N + β * N * E) ≤ LZ Λ U c β
  upper : LZ Λ U c (β / 2) ≤ -(N * Real.log β) + A * (N + β * N * E)

noncomputable def rewardOn (β θ : ℝ) (Λ : Set Plane) {N : ℕ}
    (U H : (Fin N → Plane) → ℝ) (s : Set (Fin N → Plane)) : ℝ≥0∞ :=
  (N.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x in confs Λ N,
    s.indicator (fun x => ENNReal.ofReal (Real.exp (-β * U x + θ * β * H x))) x

/-- The one remaining contribution when `E < 1 / β`. -/
def Core (β θ L C E c : ℝ) (Λ : Set Plane) {N : ℕ} (U H : (Fin N → Plane) → ℝ) : Prop :=
  rewardOn β θ Λ U H {x | U x - c ≤ L * N / β ∧ N * E < H x} ≤
    ENNReal.ofReal (Real.exp (Real.log (partition β Λ U) + C * β * N * E))

namespace TwoTemps

variable (h : TwoTemps β θ₀ A E c Λ U H)
include h

lemma reward_tail (ht : θ ≤ θ₀) (s : Set (Fin N → Plane)) (r : ℝ)
    (hs : ∀ x ∈ s, r ≤ U x - c) :
    rewardOn β θ Λ U H s ≤
      ENNReal.ofReal (Real.exp (LZ Λ U c (β / 2) - β * c - β / 4 * r)) := by
  have hb := h.hb
  have hu := h.ens.lintegral_eq (show 0 ≤ β / 2 by positivity)
  rw [show LZ Λ U c (β / 2) - β * c - β / 4 * r =
    -β * c - β / 4 * r + LZ Λ U c (β / 2) by ring, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ← hu, mul_left_comm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right (lintegral_mono_ae ?_) _
  filter_upwards [h.gap] with x hx
  by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have h1 := mul_le_mul_of_nonneg_right ht (h.bounds x).1
    linarith only [mul_le_mul_of_nonneg_left hx hb.le, mul_le_mul_of_nonneg_left h1 hb.le,
      mul_le_mul_of_nonneg_left (hs x hxs) hb.le]
  rw [indicator_of_notMem hxs]; exact zero_le

lemma reward_upper (ht : θ ≤ θ₀) :
    rewarded β θ Λ U H ≤ ENNReal.ofReal (Real.exp (LZ Λ U c (β / 2) - β * c)) := by
  have h0 : ∀ᵐ x ∂volume.restrict (confs Λ N), 0 ≤ U x - c := by
    filter_upwards [h.gap] with x hx
    exact le_trans (mul_nonneg (mul_nonneg (by norm_num) h.ht.le) (h.bounds x).1) hx
  have h1 := h.reward_tail ht {x | 0 ≤ U x - c} 0 (fun _ hx => hx)
  rw [mul_zero, sub_zero] at h1
  refine le_trans ?_ h1
  unfold rewarded rewardOn
  refine mul_le_mul_right (lintegral_mono_ae ?_) _
  filter_upwards [h0] with x hx
  rw [indicator_of_mem (show x ∈ {x | 0 ≤ U x - c} from hx)]

/-- The reference per particle is independent of `N` whenever `e` is.
The centre `c` may include the frozen exterior correction. -/
theorem matched {D : ℝ} (hD : 0 ≤ D) (hc : |c - N * e| ≤ D * N * E) :
    Matched β θ₀ (A + D) (-Real.log β - β * e) (E + 1 / β) Λ U H := by
  have hb := h.hb
  have he := h.he
  have h1 : (A + D) * β * N * (E + 1 / β) =
      A * (N + β * N * E) + D * N + β * (D * N * E) := by field_simp; ring
  obtain ⟨hl, hu⟩ := abs_le.mp hc
  refine Matched.of_reward hb.le h.ht.le h.meas h.bounds ?_ ?_
  · rw [h1, ← Real.le_log_iff_exp_le (h.ens.partition_pos hb.le)]
    have h2 := h.lower
    unfold LZ at h2
    linarith only [h2, mul_le_mul_of_nonneg_left hu hb.le, mul_nonneg hD (Nat.cast_nonneg (α := ℝ) N)]
  · refine (h.reward_upper le_rfl).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    rw [h1]
    linarith only [h.upper, mul_le_mul_of_nonneg_left hl hb.le, mul_nonneg hD (Nat.cast_nonneg (α := ℝ) N)]

lemma ratio : LZ Λ U c (β / 2) - LZ Λ U c β ≤ 2 * A * (N + β * N * E) := by
  linarith only [h.lower, h.upper]

/-- The high-energy part, including its full reward, has relative weight
at most `exp (-N)` when the geometric cost is at most `1/β`. -/
lemma tail_relative (ht : θ ≤ θ₀) (hs : E ≤ 1 / β) (hL : 4 * (4 * A + 1) ≤ L) :
    rewardOn β θ Λ U H {x | L * N / β < U x - c} ≤
      ENNReal.ofReal (Real.exp (Real.log (partition β Λ U) - N)) := by
  have hb := h.hb
  have h1 : N + β * N * E ≤ 2 * (N : ℝ) := by
    have ht' := (le_div_iff₀ hb).mp hs
    linarith [mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) N)]
  have h2 := h.ratio.trans (mul_le_mul_of_nonneg_left h1 (by have := h.ha; positivity))
  refine (h.reward_tail ht _ (L * N / β) (fun _ hx => le_of_lt hx)).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  rw [show β / 4 * (L * N / β) = L * N / 4 by field_simp]
  unfold LZ at h2 ⊢
  linarith only [h2, mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℝ) N)]

private lemma base_reward (hθ : 0 ≤ θ) :
    rewardOn β θ Λ U H {x | H x ≤ N * E} ≤
      ENNReal.ofReal (Real.exp (Real.log (partition β Λ U) + θ * β * N * E)) := by
  have hb := h.hb
  have hu := h.ens.lintegral_eq hb.le
  rw [show Real.log (partition β Λ U) + θ * β * N * E =
    θ * β * N * E - β * c + LZ Λ U c β by unfold LZ; ring, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ← hu, mul_left_comm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right (lintegral_mono fun x => ?_) _
  by_cases hx : H x ≤ N * E
  · rw [indicator_of_mem (show x ∈ {x | H x ≤ N * E} from hx),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left hx (mul_nonneg hθ hb.le)]))
  rw [indicator_of_notMem (show x ∉ {x | H x ≤ N * E} from hx)]
  exact zero_le

private lemma split_reward (θ L : ℝ) :
    rewarded β θ Λ U H ≤ rewardOn β θ Λ U H {x | H x ≤ N * E} +
      rewardOn β θ Λ U H {x | L * N / β < U x - c} +
      rewardOn β θ Λ U H {x | U x - c ≤ L * N / β ∧ N * E < H x} := by
  unfold rewarded rewardOn
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_right ?_ _
  have hw : Measurable (fun x => ENNReal.ofReal (Real.exp (-β * U x + θ * β * H x))) :=
    ((h.ens.mU.const_mul (-β)).add (h.meas.const_mul (θ * β))).exp.ennreal_ofReal
  have h1 := hw.indicator (measurableSet_le h.meas (measurable_const (a := (N : ℝ) * E)))
  have h2 := hw.indicator (measurableSet_lt (measurable_const (a := L * N / β)) (h.ens.mU.sub_const c))
  rw [← lintegral_add_left h1, ← lintegral_add_left (by exact h1.add h2)]
  refine lintegral_mono fun x => ?_
  rcases le_or_gt (H x) (N * E) with hx | hx
  · refine le_add_right (le_add_right ?_)
    rw [indicator_of_mem (show x ∈ {x | H x ≤ N * E} from hx)]
  rcases lt_or_ge (L * N / β) (U x - c) with hy | hy
  · refine le_add_right (le_add_left ?_)
    rw [indicator_of_mem (show x ∈ {x | L * N / β < U x - c} from hy)]
  refine le_add_left ?_
  rw [indicator_of_mem (show x ∈ {x | U x - c ≤ L * N / β ∧ N * E < H x} from ⟨hy, hx⟩)]

theorem compare_core (hθ : 0 < θ) (ht : θ ≤ θ₀) (hC : 0 < C)
    (hL : 4 * (4 * A + 1) ≤ L) (hsize : 1 ≤ β * N * E)
    (hc : E < 1 / β → Core β θ L C E c Λ U H) :
    Comparison β θ (4 * A + C + θ + 2) E Λ U H := by
  have hb := h.hb
  have ha := h.ha
  have he := h.he
  let F := Real.log (partition β Λ U)
  refine Comparison.of_reward (F := F) hb.le hθ.le h.meas h.bounds ?_ ?_
  · refine (Real.exp_le_exp.mpr (sub_le_self _ (by positivity))).trans ?_
    unfold F; rw [Real.exp_log (h.ens.partition_pos hb.le)]
  rcases lt_or_ge E (1 / β) with hs | hs
  swap
  · refine (h.reward_upper ht).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have h1 : N ≤ β * (N : ℝ) * E := by
      linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mp hs) (Nat.cast_nonneg (α := ℝ) N)]
    have h2 := h.ratio
    unfold F
    unfold LZ at h2 ⊢
    linarith only [h2, mul_le_mul_of_nonneg_left h1 ha.le, show 0 ≤ (C + θ + 2) * β * N * E by positivity]
  let B := F + (C + θ) * β * N * E
  have h1 : F + θ * β * N * E ≤ B := by unfold B; linarith [show 0 ≤ C * β * N * E by positivity]
  have h2 : F - N ≤ B := by
    unfold B
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  have h3 : F + C * β * N * E ≤ B := by unfold B; linarith [show 0 ≤ θ * β * N * E by positivity]
  have step {s : ℝ} (hle : s ≤ B) := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle)
  have h4 := hc hs
  unfold Core at h4
  refine (h.split_reward θ L).trans ((add_le_add (add_le_add
    ((h.base_reward hθ.le).trans (step h1)) ((h.tail_relative ht hs.le hL).trans (step h2)))
      (h4.trans (step h3))).trans ?_)
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.exp_le_exp.mpr
    (show B + 2 ≤ F + (4 * A + C + θ + 2) * β * N * E by
      unfold B; linarith [show 0 ≤ A * β * N * E by positivity])))
  rw [Real.exp_add B 2]
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 2) (Real.exp_pos B).le]

end TwoTemps

end LJ.Exp.Finite
