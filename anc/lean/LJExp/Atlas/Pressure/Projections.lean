import LJExp.Atlas.Pressure.BlockDual
import LJExp.Atlas.Pressure.Pairing

/-! # Constant and nonconstant projections in the coupled trace -/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation LJ.Exp.Euclidean
open LJ.Low (Site)

variable {I : Type} [Fintype I] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {π : Ω → Vec (dim I)} {F : (I → Plane) → ℝ} {g : (I → Plane) → ℝ}
  {t c a D δ : ℝ} {L d : ℕ} {o : Site}
  {X : Site → (I → Plane) →L[ℝ] Plane}

lemma mass_observe (hp : MeasurePreserving π μ (prob (potential F t))) (ht : 0 < t)
    (hf : Continuous F) (hk : ∀ x, 0 ≤ F x) (h : Pinned.Moments (potential F t) a)
    (hc : 0 < c) (hc' : c ≤ 1)
    (hg : ∀ x v, c*g v ≤ F (x+v)+F (x-v)-2*F x)
    (A : (I → Plane) →L[ℝ] Plane) (hD : 0 < D)
    (ha : ∀ v, ‖A v‖^2 ≤ D*(g v+t*squares v)) :
    Mean μ (fun x => ‖A (sample π x)‖^2) (obsConst c*D) := by
  refine (sample_bound hp ht hf hk h A (div_pos hD hc) fun x v => (ha v).trans ?_).mono
    (le_of_eq (by unfold obsConst; ring))
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_assoc,mul_comm _ c]
  refine mul_le_mul_of_nonneg_left ?_ hD.le
  linarith only [hg x v,mul_le_mul_of_nonneg_right hc' (mul_nonneg ht.le (squares_nn v)),
    mul_nonneg ht.le (squares_nn v)]

def projection (δ t : ℝ) (d : ℕ) := t^δ/t*((d:ℝ)^δ)^2/(d:ℝ)^2

lemma proj_pos (ht : 0 < t) (hd : 0 < d) (δ : ℝ) : 0 < projection δ t d := by
  unfold projection; positivity

lemma interpolate (ht : 0 < t) (hd : 0 < d) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x ≤ y) (h' : x ≤ z/(t*(d:ℝ)^2)) :
    x ≤ projection δ t d * (y+z) := by
  let Q := t*(d:ℝ)^2
  have hQ : 0 < Q := by unfold Q; positivity
  have he : projection δ t d = Q^δ/Q := by
    unfold projection Q
    rw [Real.mul_rpow ht.le (sq_nonneg _),
      show ((d:ℝ)^2)^δ = ((d:ℝ)^δ)^2 by
        rw [← Real.rpow_two (d:ℝ),← Real.rpow_mul (by positivity),
          ← Real.rpow_mul_natCast (by positivity)]
        push_cast; ring_nf]
    ring
  rw [he]
  rcases le_total Q 1 with hq|hq
  · have e := Real.rpow_le_rpow_of_exponent_ge hQ hq hδ'
    rw [Real.rpow_one] at e
    exact h.trans ((le_add_of_nonneg_right hz).trans
      (le_mul_of_one_le_left (add_nonneg hy hz) ((one_le_div hQ).mpr e)))
  change x ≤ z/Q at h'
  rw [div_mul_eq_mul_div]
  exact h'.trans (div_le_div_of_nonneg_right ((le_add_of_nonneg_left hy).trans
    (le_mul_of_one_le_left (add_nonneg hy hz) (Real.one_le_rpow hq hδ.le))) hQ.le)

lemma av_sq {S : Finset Site} (hs : S.Nonempty) (v : Site → Plane) :
    (S.card:ℝ)*‖av S v‖^2 ≤ sq S v := by simpa only [sub_zero,sq] using av_bound hs v 0

lemma child_bound (hd : 0 < d) (hδ : 0 < δ) (hδ' : δ ≤ 1) (ht : 0 < t)
    (k : Corners) (v : Site → Plane) {B C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hg : G (tile o (2*d)) v ≤ 12*B) (hs : sq (tile o (2*d)) v ≤ C) :
    ‖av (tile (corner o d k) d) v - av (tile o (2*d)) v‖^2 ≤
      192*projection δ t d*(B+t*C) := by
  let U := tile (corner o d k) d
  let V := tile o (2*d)
  have hU : U.Nonempty := card_pos.mp (by simp only [U,tile_card]; positivity)
  have hV : V.Nonempty := card_pos.mp (by simp only [V,tile_card]; positivity)
  have hi := child_sub o d k
  rw [mul_comm (192:ℝ),mul_assoc,mul_add]
  refine interpolate ht hd hδ hδ' (by positivity) (by positivity) ?_ ?_
  · have h := avg_diff_bound (by omega) hU hi v
    simp only [U,tile_card,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq ?_)
    field_simp; ring
  have h₁ := (av_sq hU v).trans ((sq_mono hi v).trans hs)
  have h₂ := (av_sq hV v).trans hs
  simp only [U,V,tile_card,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at h₁ h₂
  rw [le_div_iff₀ (by positivity)]
  have h₃ := mul_le_mul_of_nonneg_left (norm_sq_sub_le (av U v) (av V v)) (sq_nonneg (d:ℝ))
  have h₄ : (d:ℝ)^2*‖av U v-av V v‖^2 ≤ 192*C := by
    change (d:ℝ)^2 * ‖av U v‖^2 ≤ C at h₁
    change (2*(d:ℝ))^2 * ‖av V v‖^2 ≤ C at h₂
    linarith only [h₁,h₂,h₃,hc]
  unfold U V at h₄
  linarith only [mul_le_mul_of_nonneg_left h₄ ht.le]

lemma project_mean (hp : MeasurePreserving π μ (prob (potential F t))) (ht : 0 < t)
    (hf : Continuous F) (hk : ∀ x, 0 ≤ F x) (h : Pinned.Moments (potential F t) a)
    (hc : 0 < c) (hc' : c ≤ 1) (hg : ∀ x v, c*g v ≤ F (x+v)+F (x-v)-2*F x)
    (hn : ∀ v, 0 ≤ g v)
    (hX : ∀ v, G (Gap.box L) (fun i => X i v) ≤ 12*g v)
    (hs : ∀ v, sq (Gap.box L) (fun i => X i v) ≤ squares v)
    (hd : 0 < d) (ho : tile o (2*d) ⊆ Gap.box L) (hδ : 0 < δ) (hδ' : δ ≤ 1) (k : Corners) :
    Mean μ (fun x =>
      ‖av (tile (corner o d k) d) (fun i => X i (sample π x)) -
        av (tile o (2*d)) (fun i => X i (sample π x))‖^2)
      (obsConst c*(192*projection δ t d)) := by
  have h₀ := mass_observe hp ht hf hk h hc hc' hg
    (avMap (tile (corner o d k) d) X-avMap (tile o (2*d)) X)
    (mul_pos (by norm_num) (proj_pos ht hd δ) : 0 < 192*projection δ t d)
    (fun v => by
      rw [sub_apply,avMap_apply,avMap_apply]
      exact child_bound hd hδ hδ' ht k _ (hn v) (squares_nn v)
        ((G_mono ho _).trans (hX v)) ((sq_mono ho _).trans (hs v)))
  simpa only [sub_apply,avMap_apply] using h₀

end LJ.Exp.Atlas.Pressure
