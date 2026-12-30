import LJExp.Atlas.Pressure.Resolution
import LJExp.Atlas.Pressure.Coupling

/-! # Summing the trace pairing with scale-dependent marginal bounds

The mass controls the coarse mean differences, and gradient duality
controls the fine ones. A positive exponent `δ` makes the sum geometric.
-/

open Finset MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration
open LJ.Low (Site)

variable {δ C p : ℝ}
def fee (δ : ℝ) := 16 / ((2:ℝ)^δ - 1)^2

lemma growth (hd : 0 < δ) : 0 < (2:ℝ)^δ - 1 :=
  sub_pos.mpr (Real.one_lt_rpow (by norm_num) hd)

lemma fee_pos (hd : 0 < δ) : 0 < fee δ := by
  have := growth hd
  unfold fee; positivity

private lemma payment (hd : 0 < δ) (hp : 0 < p) {d : ℝ} (hd' : 0 < d) :
    4 * (fee δ*C*d^2*d^δ/p) +
      8*(2*d)^2/(2*((2:ℝ)^δ-1)*p*d^δ) * (4*(d^2*(C*(d^δ)^2/d^2))) =
      fee δ*C*(2*d)^2*(2*d)^δ/p := by
  have := growth hd
  rw [Real.mul_rpow (by norm_num) hd'.le]
  unfold fee
  field_simp
  ring

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem fractional (A B : Ω → Site → Plane) (hδ : 0 < δ) (hc : 0 ≤ C)
    (j : ℕ) (o : Site) (hp : 0 < p)
    (h : ∀ a d, 0 < d → tile a (2*d) ⊆ tile o (2^j) → ∀ k : Corners,
      Mean μ (fun x => ‖av (tile (corner a d k) d) (B x)-av (tile a (2*d)) (B x)‖^2)
        (C*((d:ℝ)^δ)^2/(d:ℝ)^2)) :
    let r := (2:ℝ)^j
    ∃ E : Ω → ℝ, Mean μ E (fee δ*C*r^2*r^δ/p) ∧ ∀ x,
      pairing (tile o (2^j)) (A x) (B x) ≤ p*r^δ*G (tile o (2^j)) (A x)+E x := by
  have hf := fee_pos hδ
  induction j generalizing o with
  | zero =>
    refine ⟨fun _ => 0,⟨integrable_zero _ _ _,by rw [integral_zero]; positivity⟩,fun x => ?_⟩
    have e : tile o 1 = {o} := by
      ext i; simp only [tile,axis,mem_product,mem_Ico,mem_singleton,Prod.ext_iff]; omega
    have hn := mul_nonneg hp.le (G_nn (tile o 1) (A x))
    rw [e] at hn
    simpa [e,pairing,centered,av] using hn
  | succ j ih =>
    let d := 2^j
    have hd : 0 < d := by unfold d; positivity
    have he : (2:ℝ)^j = d := by unfold d; push_cast; rfl
    rw [pow_succ' (2:ℕ) j,show (2:ℕ)^j = d from rfl] at h ⊢
    rw [pow_succ' (2:ℝ) j,he]
    let S := tile o (2*d)
    let T := fun k => tile (corner o d k) d
    have step (k : Corners) := ih (corner o d k)
      (fun a l hl hs => h a l hl (hs.trans (child_sub o d k)))
    simp only [he] at step
    choose E hE hstep using step
    let F := fun k x => ‖av (T k) (B x)-av S (B x)‖^2
    have hF (k) : Mean μ (F k) (C*((d:ℝ)^δ)^2/(d:ℝ)^2) :=
      h o d hd (Finset.Subset.refl _) k
    let q := 2*((2:ℝ)^δ-1)*p*(d:ℝ)^δ
    have hq : 0 < q := by have := growth hδ; unfold q; positivity
    have hpay := (Mean.sum univ hE).add ((Mean.sum univ fun k =>
      (hF k).mul (sq_nonneg (d:ℝ))).mul (show 0 ≤ 8*((2:ℝ)*d)^2/q by positivity))
    refine ⟨_,hpay.mono ?_,fun x => ?_⟩
    · simp only [sum_const,card_univ,Corners,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      exact (payment (C := C) hδ hp (by positivity : 0 < (d:ℝ))).le
    refine (split_pair (A x) (B x) o hd hq).trans ?_
    have hh := sum_le_sum (s := univ) fun k _ => hstep k x
    have hs : ∑ k, G (T k) (A x) = G S (A x) := (tile_split o d (gRow (A x))).symm
    rw [sum_add_distrib,← mul_sum] at hh
    change (∑ k, pairing (T k) (A x) (B x)) ≤ p*(d:ℝ)^δ * (∑ k, G (T k) (A x)) + _ at hh
    rw [hs] at hh
    change _ + q/2*G S (A x) + 8*((2:ℝ)*d)^2/q * ∑ k, (d:ℝ)^2 * F k x ≤
      p*(2*(d:ℝ))^δ*G S (A x) + ((∑ k, E k x) + 8*((2:ℝ)*d)^2/q * ∑ k, (d:ℝ)^2 * F k x)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg d)]
    unfold q
    linarith only [hh]

end LJ.Exp.Atlas.Pressure
