import LJExp.Statements
import LJExp.Pois
import LJLocal.GibbsDefect

/-! # The sixfold mark: finite sums, ties, translations and bounds -/

open MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Local

variable {ℓ q : ℝ} {S : Set Plane} {x y z : Plane}

def bond (v : Plane) : ℂ := (toC v / (‖v‖ : ℂ)) ^ 6

lemma norm_toC (v : Plane) : ‖toC v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, Complex.normSq_apply, norm_sq_coord]
  simp [toC, pow_two]

lemma norm_bond (v : Plane) (hv : v ≠ 0) : ‖bond v‖ = 1 := by
  rw [bond, norm_pow, norm_div, norm_toC, Complex.norm_real, Real.norm_of_nonneg
    (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hv), one_pow]

lemma psi_eq (h : Exp.HexAt ℓ q S x) {ν : Fin 6 → Plane} (hi : Function.Injective ν)
    (hr : range ν = nbrs ℓ S x) :
    psi6 ℓ q S x = 1 / 6 * ∑ k, bond (ν k - x) := by
  classical
  rw [psi6, ite_eq_left h, ← hr]
  have e := (Equiv.ofInjective ν hi).tsum_eq (fun y : range ν => bond (y.1 - x))
  rw [tsum_fintype] at e
  exact congrArg ((1 / 6 : ℂ) * ·) e.symm

lemma norm_psi (ℓ q : ℝ) (S : Set Plane) (x : Plane) : ‖psi6 ℓ q S x‖ ≤ 1 := by
  by_cases h : Exp.HexAt ℓ q S x
  · obtain ⟨_, ν, hi, hr, _⟩ := show Exp.HexAt ℓ q S x from h
    have hv (k : Fin 6) : ν k ∈ nbrs ℓ S x := hr ▸ mem_range_self k
    have hn (k : Fin 6) := norm_bond (ν k - x) (sub_ne_zero.mpr (hv k).2.1)
    rw [psi_eq h hi hr, norm_mul]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans
    norm_num [hn]
  · simp [psi6, h]

lemma closest_unique (hx : IsClosest ℓ S z x) (hy : IsClosest ℓ S z y) : x = y := by
  have a := hx.2.2 y hy.1
  have b := hy.2.2 x hx.1
  rcases a with a | ⟨a, a'⟩
  · rcases b with b | ⟨b, _⟩ <;> linarith
  rcases b with b | ⟨_, b'⟩
  · linarith
  rcases a' with a' | ⟨e, e'⟩
  · rcases b' with b' | ⟨b', _⟩ <;> linarith
  rcases b' with b' | ⟨_, f⟩
  · linarith
  ext i
  fin_cases i
  · exact e
  · exact le_antisymm e' f

lemma closest_exists (T : Config) (hx : x ∈ T.1) (hd : ‖x - z‖ ≤ 7 / 10 * ℓ) :
    ∃ y, IsClosest ℓ T.1 z y := by
  classical
  let A := T.trace (7 / 10 * ℓ + ‖z‖)
  have mem (v : Plane) (hv : v ∈ T.1) (h : ‖v - z‖ ≤ 7 / 10 * ℓ) : v ∈ A :=
    (T.mem_trace).mpr ⟨hv, by linarith [norm_le_norm_add_norm_sub' v z]⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image A (fun v => ‖v - z‖) ⟨x, mem x hx hd⟩
  let B := A.filter (fun v => ‖v - z‖ = ‖a - z‖)
  obtain ⟨b, hb, h0⟩ := Finset.exists_min_image B (fun v => v 0)
    ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  obtain ⟨y, hy, h1⟩ := Finset.exists_min_image (B.filter fun v => v 0 = b 0) (fun v => v 1)
    ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
  obtain ⟨hyB, e⟩ := Finset.mem_filter.mp hy
  obtain ⟨hyA, d⟩ := Finset.mem_filter.mp hyB
  have hdy := d.le.trans ((hmin x (mem x hx hd)).trans hd)
  refine ⟨y, (T.mem_trace.mp hyA).1, hdy, fun v hv => ?_⟩
  rcases lt_or_ge ‖y - z‖ ‖v - z‖ with h | h
  · exact Or.inl h
  have hvA := mem v hv (h.trans hdy)
  have he := le_antisymm (d.le.trans (hmin v hvA)) h
  have hvB : v ∈ B := Finset.mem_filter.mpr ⟨hvA, he.symm.trans d⟩
  refine Or.inr ⟨he, ?_⟩
  rcases (e.le.trans (h0 v hvB)).eq_or_lt with h' | h'
  · exact Or.inr ⟨h', h1 v (Finset.mem_filter.mpr ⟨hvB, h'.symm.trans e⟩)⟩
  · exact Or.inl h'

lemma mark_eq (h : IsClosest ℓ S z x) : markAt ℓ q S z = psi6 ℓ q S x := by
  have e : ∃ x, IsClosest ℓ S z x := ⟨x, h⟩
  simp only [markAt, e, dite_true, closest_unique e.choose_spec h]

lemma norm_mark (ℓ q : ℝ) (S : Set Plane) (z : Plane) : ‖markAt ℓ q S z‖ ≤ 1 := by
  unfold markAt
  split
  · exact norm_psi _ _ _ _
  · simp

lemma hex_add (T : Config) (u : Plane) (h : Exp.HexAt ℓ q T.1 x) :
    Exp.HexAt ℓ q (T.shift u).1 (x + u) := by
  obtain ⟨hx, ν, hi, hr, hl, hs, hc⟩ := h
  refine ⟨T.mem_shift.mpr hx, fun i => ν i + u, (add_left_injective u).comp hi, ?_, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨i, rfl⟩
      have hν : ν i ∈ nbrs ℓ T.1 x := hr ▸ mem_range_self i
      exact ⟨T.mem_shift.mpr hν.1, fun e => hν.2.1 (add_right_cancel e), by
        rw [add_sub_add_right_eq_sub]; exact hν.2.2⟩
    · rintro ⟨⟨v, hv, rfl⟩, hne, hd⟩
      rw [add_sub_add_right_eq_sub] at hd
      have hv' : v ∈ nbrs ℓ T.1 x := ⟨hv, fun e => hne (by rw [e]), hd⟩
      rw [← hr] at hv'
      obtain ⟨i, rfl⟩ := hv'
      exact ⟨i, rfl⟩
  · simpa only [add_sub_add_right_eq_sub]
  · simpa only [add_sub_add_right_eq_sub]
  · simpa only [add_sub_add_right_eq_sub]

lemma psi_add (ℓ q : ℝ) (T : Config) (u x : Plane) :
    psi6 ℓ q (T.shift u).1 (x + u) = psi6 ℓ q T.1 x := by
  by_cases h : Exp.HexAt ℓ q T.1 x
  · have h' := hex_add T u h
    obtain ⟨_, ν, hi, hr, _⟩ := show Exp.HexAt ℓ q T.1 x from h
    have er : range (fun i => ν i + u) = nbrs ℓ (T.shift u).1 (x + u) := by
      rw [← Function.comp_def (fun v => v + u) ν, range_comp, hr]
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨T.mem_shift.mpr hv.1, fun e => hv.2.1 (add_right_cancel e), by
          rw [add_sub_add_right_eq_sub]; exact hv.2.2⟩
      · rintro ⟨⟨v, hv, rfl⟩, hne, hd⟩
        rw [add_sub_add_right_eq_sub] at hd
        exact ⟨v, ⟨hv, fun e => hne (by rw [e]), hd⟩, rfl⟩
    rw [psi_eq h' ((add_left_injective u).comp hi) er, psi_eq h hi hr]
    simp only [Function.comp_apply, add_sub_add_right_eq_sub]
  · have h' : ¬ Exp.HexAt ℓ q (T.shift u).1 (x+u) := fun hx =>
      h (by simpa only [Config.shift_shift, add_neg_cancel, Config.shift_zero,
        add_neg_cancel_right] using hex_add _ (-u) hx)
    simp [psi6, h, h']

lemma closest_add (T : Config) (u : Plane) (h : IsClosest ℓ T.1 z x) :
    IsClosest ℓ (T.shift u).1 (z + u) (x + u) := by
  refine ⟨T.mem_shift.mpr h.1, by rw [add_sub_add_right_eq_sub]; exact h.2.1, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  simpa only [add_sub_add_right_eq_sub, PiLp.add_apply, add_lt_add_iff_right,
    add_le_add_iff_right, add_left_inj] using h.2.2 y hy

lemma mark_add (ℓ q : ℝ) (T : Config) (u z : Plane) :
    markAt ℓ q (T.shift u).1 (z + u) = markAt ℓ q T.1 z := by
  by_cases h : ∃ x, IsClosest ℓ T.1 z x
  · obtain ⟨x, hx⟩ := h
    rw [mark_eq hx, mark_eq (closest_add T u hx), psi_add]
  · have h' : ¬ ∃ y, IsClosest ℓ (T.shift u).1 (z + u) y := by
      rintro ⟨y, hy⟩
      exact h ⟨y + -u, by simpa only [Config.shift_shift, add_neg_cancel, Config.shift_zero,
        add_neg_cancel_right] using closest_add _ (-u) hy⟩
    simp [markAt, h, h']

end LJ.Exp.Six
