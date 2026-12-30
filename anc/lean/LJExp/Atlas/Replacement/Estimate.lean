import LJExp.Atlas.Replacement.Total

/-! # From gradient couplings to the signed work estimate

One coupling per enlarged square suffices. Neither the coupling nor
the origin of the chart must agree on overlaps.
-/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Replacement
open LJ Deformation Vibration
open Labels (Flag Stars)
open LJ.Exp.Euclidean (Vec dim pack potential prob centered Coupled)

variable {I J : Type} [Fintype I] [Fintype J] {K : I → Prop}
  {q n ℓ a A B c C D R : ℝ} {m κ β : ℝ} {χ : ℝ → ℝ} {L : Response}
  {y : I → Plane} (s : Stars (Gap.far K y R) q y)
  {T : (J → Plane) →L[ℝ] (I → Plane)} {M j d : ℕ} [NeZero M] {Q : Measure (Vec (dim J))}

def depth (d : ℕ) : ℝ := 2*d+204

lemma depth_one (d : ℕ) : 1 ≤ depth d := by unfold depth; linarith [Nat.cast_nonneg (α := ℝ) d]

def estimate (d : ℕ) (n a A B c C D : ℝ) :=
  bound (depth d) n a ((10*A*a+4*B)*(4*C)) (localPrice n A B c C)
    (gradPrice n a A B*D+4*C)

lemma estimate_nn (ha : 0 < a) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (d : ℕ) (n : ℝ) : 0 ≤ estimate d n a A B c C D := by
  have := weightSum_nonneg n
  exact bound_nn (depth_one _) (by positivity) (by unfold localPrice; positivity)
    (by unfold gradPrice; positivity) _ _

lemma estimate_mono (hl : 0 < ℓ) (hle : ℓ ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (d : ℕ) (n : ℝ) :
    estimate d n ℓ A B c C D ≤ estimate d n a A B c C D := by
  have := weightSum_nonneg n
  have := hl.trans_le hle
  unfold estimate bound pinPrice weightPrice gradPrice localPrice
  gcongr

omit [NeZero M] in
lemma cover_conditions (hpin : ∃ i, K i) (hd : ∀ i j, length y i j ≤ M) {z : Flag I}
    (hj : 1 ≤ j) (h : (group s K (depth d) j z).Nonempty) :
    16*(2*j) ≤ M ∧ d*(2*j) ≤ M ∧ deep K y z.1 (d*↑(2*j:ℕ)) ∧
    deep K y z.1 (100*(j:ℝ)+40) := by
  have h₁ := (group_depth s h).1
  have h₂ := (depth_lt hpin hd h₁).le
  unfold depth at h₁ h₂
  have h₃ : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h₄ : 0 ≤ (d:ℝ)*j := by positivity
  refine ⟨?_,?_,h₁.mono ?_,h₁.mono ?_⟩
  · exact_mod_cast (show (16:ℝ)*(2*j) ≤ M by linarith)
  · exact_mod_cast (show (d:ℝ)*(2*j) ≤ M by linarith)
  · push_cast; linarith
  linarith

omit [Fintype I] in
lemma chart_gap (T : (J → Plane) →L[ℝ] (I → Plane)) (z : Flag I)
    (x : Vec (dim J) × Vec (dim (Tor M))) :
    gapField (chartMap s z T) Prod.fst Prod.snd x =
      Pressure.field s z (T ((pack J).symm x.1)) -
        Pressure.periodic M ((pack (Tor M)).symm x.2) := by
  funext i
  rw [gapField,Pi.sub_apply,sample,chartMap_apply]; rfl

set_option maxHeartbeats 800000 in
theorem expectation [IsProbabilityMeasure Q] (hn : 2 < n) (hl : 0 < ℓ) (hle : ℓ ≤ a)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : Expansion (Wz m n χ κ β) n ℓ A L) (hf : Forces (Wz m n χ κ β) n ℓ B)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000) (hR : 0 ≤ R)
    (hpin : ∃ i, K i) (hd : ∀ i j, length y i j ≤ M)
    (hm : Pinned.Moments (Vibration.energy m n χ κ β ℓ M) (C*Pinned.H M))
    (hx : ∀ i, Mean Q (fun x => ‖pulled T x i‖^2) (C*Pinned.H M))
    (hQ : MemLp id 2 Q) (hz : centered Q)
    {F : (Tor M → Plane) → ℝ} (hc : 0 < c)
    (hk : Euclidean.SmoothEnergy (Euclidean.lift (potential F (mass M/2))))
    (hg : ∀ x v, c*gradSq v ≤ F (x+v)+F (x-v)-2*F x)
    (htor : potential F (mass M/2) = Vibration.energy m n χ κ β ℓ M)
    (hz' : centered (prob (potential F (mass M/2))))
    (d : ℕ) (hlocal : ∀ (z : Flag I) (j : ℕ), 1 ≤ j → d*j ≤ M →
      deep K y z.1 (d*(j:ℝ)) →
      ∃ μ, Coupled Q (prob (potential F (mass M/2))) μ ∧
        Mean μ (fun x => Pressure.G (Gap.box j)
          (Pressure.field s z (T ((pack J).symm x.1)) -
            Pressure.periodic M ((pack (Tor M)).symm x.2))) D) :
    -(∫ x, first s (Wz m n χ κ β) ℓ L M (pulled T x) ∂Q) -
      prediction s m n χ κ β ℓ L M ≤
      estimate d n a A B c C D/12 * (Labels.kCount K+Labels.strain q y)*Pinned.H M := by
  let U := (10*A*ℓ+4*B)*(4*C)
  let V := localPrice n A B c C
  let B₀ := gradPrice n ℓ A B * D + 4*C
  let f := error s T Q m n χ κ β ℓ L M
  have hw := weightSum_nonneg n
  have hu : 0 ≤ U := by unfold U; positivity
  have hv : 0 ≤ V := by unfold V localPrice; positivity
  have hb : 0 ≤ B₀ := by unfold B₀ gradPrice; positivity
  have h₁ (z v) : f z v ≤ U*Pinned.H M*Vibration.wt n v :=
    (error_bound s hl hA hB h hf hm hx z v).trans_eq (by unfold U; ring)
  have h₂ (j : ℕ) (hj : 1 ≤ j) (z) (he : (group s K (depth d) j z).Nonempty) :
      ∑ i ∈ group s K (depth d) j z, f (Gap.move s i.1 z) i.2 ≤
        B₀+V*Pinned.H M*bill s z K ℓ n (group s K (depth d) j z) := by
    obtain ⟨hM,hdj,hdep,hg'⟩ := cover_conditions s hpin hd hj he
    obtain ⟨μ,hμ,hG⟩ := hlocal z (2*j) (by omega) hdj hdep
    have hcomp (i) (hi : i ∈ group s K (depth d) j z) :
        Gap.move s i.2.1 (Gap.move s i.1 z) = Gap.move s (i.1+i.2.1) z := by
      obtain ⟨ha,hv⟩ := mem_product.mp (mem_filter.mp hi).1
      exact Pressure.compose_at s hs hq hR hg' ha (Gap.box_cut hv)
    refine patch_error s hl hA hB h hf hm hx K hn (by omega) hM
      (group_inside s (by omega) K _ z) hcomp (half_pos (mass_pos M)) hc hk hg htor hQ hz hz' hμ ?_
    simp_rw [chart_gap]; exact hG
  have h₃ := total s K hs (free_active hR) hpin hd (depth_one d) hn hl hu hv hb f h₁ h₂
  have h₄ := estimate_mono hl hle hA hB hc hC hD d n
  have h₅ := Labels.strain_nonneg q y
  have h₆ := zero_le_one.trans (Pinned.H_one M)
  rw [error_sum s hl hA hB h hf hm hx]
  exact (mul_le_mul_of_nonneg_left (h₃.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₄ (by positivity)) h₆)) (by norm_num : (0:ℝ) ≤ 1/12)).trans_eq
      (by ring)

end LJ.Exp.Atlas.Replacement
