import LJExp.Faces.Triangle

/-!
# A strict empty circle from a single good site

At tolerance at most `1/50`, the circumdiameter of a face is less
than the test radius `1.3 ℓ`. A particle in the closed circumdisc
must therefore be one of the six neighbours or the centre. Each
of the four remaining neighbours is too far from one endpoint of
the rim edge. No condition on their own stars is used.
-/

open Function Set
open scoped Real

noncomputable section
namespace LJ.Exp.Faces

open Local (cross eu ev)
open OAI.SharpPlanar (hexNat)

variable {ι : Type} {x : ι → Plane} {i j l : ι} {ν : Fin 6 → ι} {ℓ q : ℝ}

structure Circle (x : ι → Plane) (i j l : ι) where
  o : Plane
  r : ℝ
  left : ‖x i - o‖ = r
  mid : ‖x j - o‖ = r
  right : ‖x l - o‖ = r
  outside : ∀ m, m ≠ i → m ≠ j → m ≠ l → r < ‖x m - o‖

private lemma radii {U V W T R a : ℝ} (ha : 0 < a)
    (hu : |U - a| ≤ 1/50 * a) (hv : |V - a| ≤ 1/50 * a) (hw : |W - a| ≤ 1/50 * a)
    (ht : W = U + V - 2 * T) (hr : 4 * (U * V - T ^ 2) * R = U * V * W) :
    R ≤ (13 / 20) ^ 2 * a := by
  obtain ⟨u₁,u₂⟩ := abs_le.mp hu
  obtain ⟨v₁,v₂⟩ := abs_le.mp hv
  obtain ⟨w₁,w₂⟩ := abs_le.mp hw
  have h1 : (98/100*a)^2 ≤ U * V := by
    rw [pow_two]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have h2 : U * V ≤ (102/100*a)^2 := by
    rw [pow_two]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  have h3 : T ^ 2 ≤ (53/100*a)^2 := sq_le_sq' (by linarith) (by linarith)
  have h4 : 67/100 * a^2 ≤ U * V - T^2 := by linarith [sq_nonneg a]
  have h5 := mul_le_mul h2 (show W ≤ 102/100*a by linarith) (by linarith) (sq_nonneg _)
  have hpos : 0 < 4 * (U * V - T^2) := by nlinarith
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hr, h5, mul_le_mul_of_nonneg_right h4 ha.le, show 0 < a^3 by positivity]

lemma small_circle {u v : Plane} (ha : 0 < ℓ)
    (hu : |‖u‖^2 - ℓ^2| ≤ 1/50 * ℓ^2) (hv : |‖v‖^2 - ℓ^2| ≤ 1/50 * ℓ^2)
    (hw : |‖v-u‖^2 - ℓ^2| ≤ 1/50 * ℓ^2) (hc : 0 < cross u v) :
    ∃ w : Plane, ‖u-w‖ = ‖w‖ ∧ ‖v-w‖ = ‖w‖ ∧ 2 * ‖w‖ ≤ 13/10 * ℓ := by
  let U := ‖u‖^2
  let V := ‖v‖^2
  let T := inner ℝ u v
  let d := U * V - T^2
  have hd : 0 < d := (pow_pos hc 2).trans_eq (Local.cross_sq u v)
  let s := V * (U-T) / (2*d)
  let t := U * (V-T) / (2*d)
  let w := s • u + t • v
  have h1 : inner ℝ u w = U/2 := by
    unfold w
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    change s * U + t * T = U/2
    unfold s t; field_simp; unfold d; ring
  have h2 : inner ℝ v w = V/2 := by
    unfold w
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm u v]
    change s * T + t * V = V/2
    unfold s t; field_simp; unfold d; ring
  refine ⟨w, ?_, ?_, ?_⟩
  · apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    rw [norm_sub_sq_real, h1]; unfold U; ring
  · apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    rw [norm_sub_sq_real, h2]; unfold V; ring
  have he : ‖v-u‖ ^ 2 = U + V - 2*T := by
    rw [norm_sub_sq_real, real_inner_comm]; unfold U V T; ring
  have hr : 4 * d * ‖w‖^2 = U * V * ‖v-u‖^2 := by
    have hn : ‖w‖^2 = s * (U/2) + t * (V/2) := by
      rw [← real_inner_self_eq_norm_sq]
      change inner ℝ (s • u + t • v) w = _
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2]
    rw [he, hn]; unfold s t; field_simp; ring
  have hr' := radii (pow_pos ha 2) hu hv hw he hr
  linarith [le_of_sq_le_sq (show ‖w‖^2 ≤ (13/20*ℓ)^2 by rw [mul_pow]; exact hr')
    (by positivity : 0 ≤ 13/20*ℓ)]

lemma chord_far (h : Local.HexAt q (Gen.resc ℓ x) i ν) (hq : q ≤ 1/50)
    (b l : Fin 6) (hl : 3 ≤ hexNat (eu b - eu l)) :
    13/10*aLJ < ‖Gen.resc ℓ x (ν b)-Gen.resc ℓ x (ν l)‖ := by
  obtain ⟨Q,hQ⟩ := (Labels.relax h hq).near_frame
  let y := Gen.resc ℓ x
  have ha := aLJ_pos
  have h1 : 3/2*aLJ ≤ ‖ev (eu b - eu l)‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Local.norm_ev_sq]
    have h2 : (3 : ℝ) ≤ hexNat (eu b - eu l) := by exact_mod_cast hl
    linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg aLJ),sq_nonneg aLJ]
  have e : Q (ev (eu b - eu l)) = (y (ν b) - y (ν l)) +
      ((y (ν l)-y i-Q (ev (eu l))) - (y (ν b)-y i-Q (ev (eu b)))) := by
    rw [Local.ev_sub, map_sub]; abel
  rw [← Q.norm_map, e] at h1
  have h2 := h1.trans (norm_add_le _ _)
  have h3 := norm_sub_le (y (ν l)-y i-Q (ev (eu l))) (y (ν b)-y i-Q (ev (eu b)))
  unfold y at *
  linarith [hQ b, hQ l]

lemma rim_far (h : Local.HexAt q (Gen.resc ℓ x) i ν) (hq : q ≤ 1/50)
    (k b : Fin 6) (hb : b ≠ k) (hb' : b ≠ k+1) :
    13/10*aLJ < ‖Gen.resc ℓ x (ν b)-Gen.resc ℓ x (ν k)‖ ∨
    13/10*aLJ < ‖Gen.resc ℓ x (ν b)-Gen.resc ℓ x (ν (k+1))‖ := by
  have ht : ∀ k b : Fin 6, b ≠ k → b ≠ k+1 →
      3 ≤ hexNat (eu b - eu k) ∨ 3 ≤ hexNat (eu b - eu (k+1)) := by decide
  exact (ht k b hb hb').imp (chord_far h hq _ _) (chord_far h hq _ _)

lemma squared_error {v : Plane} (ha : 0 < ℓ) (h : |‖v‖^2/ℓ^2-1| ≤ q) :
    |‖v‖^2 - ℓ^2| ≤ q * ℓ^2 := by
  rw [div_sub_one (pow_pos ha 2).ne', abs_div,
    abs_of_pos (pow_pos ha 2), div_le_iff₀ (pow_pos ha 2)] at h
  exact h

theorem empty_circle (ha : 0 < ℓ) (hq : q ≤ 1/50)
    (h : Local.HexAt q (Gen.resc ℓ x) i ν) (k : Fin 6) :
    Nonempty (Circle x i (ν k) (ν (k+1))) := by
  have hg := Labels.relax h hq
  have hu := squared_error ha ((Labels.error_iff ha).mp (hg.len k))
  have hv := squared_error ha ((Labels.error_iff ha).mp (hg.len (k+1)))
  have hw := squared_error ha ((Labels.error_iff ha).mp (hg.side k))
  have hc := (Labels.cross_iff ha _ _ _ _).mp (h.ccw k)
  obtain ⟨w,h1,h2,h3⟩ := small_circle ha hu hv (by rw [sub_sub_sub_cancel_right]; exact hw) hc
  let o := w + x i
  have h4 : ‖x i - o‖ = ‖w‖ := by unfold o; rw [sub_add_eq_sub_sub_swap,sub_self,zero_sub,norm_neg]
  have h5 : ‖x (ν k) - o‖ = ‖w‖ := by unfold o; rw [sub_add_eq_sub_sub_swap]; exact h1
  have h6 : ‖x (ν (k+1)) - o‖ = ‖w‖ := by unfold o; rw [sub_add_eq_sub_sub_swap]; exact h2
  refine ⟨o, ‖w‖, h4, h5, h6, fun m hm hm' hm'' => ?_⟩
  by_contra! hm0
  have close (j : ι) (hj : ‖x j - o‖ = ‖w‖) :
      ‖Gen.resc ℓ x m - Gen.resc ℓ x j‖ ≤ 13/10*aLJ := by
    apply (Labels.radius_iff ha).mpr
    rw [← sub_sub_sub_cancel_right _ _ o]
    exact (norm_sub_le _ _).trans (by linarith)
  obtain ⟨b,hb⟩ := h.cover m hm (close _ h4)
  have hf := rim_far h hq k b (fun he => hm' (hb.symm.trans (congrArg ν he)))
    (fun he => hm'' (hb.symm.trans (congrArg ν he)))
  rw [hb] at hf
  exact hf.elim (not_lt.mpr (close _ h5)) (not_lt.mpr (close _ h6))

end LJ.Exp.Faces
