import LJExp.Atlas.Replacement.Reference

/-! # Reference-minus-intrinsic work on a deep chart -/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Replacement
open LJ Deformation Vibration
open LJ.Low (Site)
open Labels (Flag Stars)
open LJ.Exp.Euclidean (Vec dim pack potential prob centered Coupled)

variable {I J : Type} [Fintype I] [Fintype J] {K P : I → Prop} {q n ℓ A B c t C D R : ℝ}
  {m κ β : ℝ} {χ : ℝ → ℝ} {L : Response} {y : I → Plane} (s : Stars P q y)
  {T : (J → Plane) →L[ℝ] (I → Plane)} {M j : ℕ} [NeZero M] {Q : Measure (Vec (dim J))}

def chartMap (z : Flag I) (T : (J → Plane) →L[ℝ] (I → Plane)) (i : Site) :=
  (view s (Gap.move s i z)).comp (pulled T)

omit [Fintype I] in
lemma chartMap_apply (z : Flag I) (T : (J → Plane) →L[ℝ] (I → Plane)) (i : Site)
    (x : Vec (dim J)) :
    chartMap s z T i x = Intrinsic.read (pulled T x) (Gap.move s i z) := view_eq ..

def graphMean (T : (J → Plane) →L[ℝ] (I → Plane)) (Q : Measure (Vec (dim J)))
    (W : Plane → Plane → ℝ) (ℓ : ℝ) (L : Response) (z : Flag I) (v : NZ) :=
  ∫ x, linear s W ℓ L z v (pulled T x) ∂Q

def error (T : (J → Plane) →L[ℝ] (I → Plane)) (Q : Measure (Vec (dim J)))
    (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (L : Response) (M : ℕ) [NeZero M]
    (z : Flag I) (v : NZ) :=
  periodicMean s m n χ κ β ℓ L M z v - graphMean s T Q (Wz m n χ κ β) ℓ L z v

variable (hl : 0 < ℓ) (ha : 0 ≤ A) (hb : 0 ≤ B)
  (h : Expansion (Wz m n χ κ β) n ℓ A L) (hf : Forces (Wz m n χ κ β) n ℓ B)
  (hm : Pinned.Moments (Vibration.energy m n χ κ β ℓ M) (C*Pinned.H M))
  (hx : ∀ i, Mean Q (fun x => ‖pulled T x i‖^2) (C*Pinned.H M))

omit [Fintype I] [NeZero M] in
include hx in
lemma read_mean (w : Flag I) : Mean Q (fun x => ‖Intrinsic.read (pulled T x) w‖^2)
    (C*Pinned.H M) := by
  simp only [read_norm]; exact hx _

omit [NeZero M] in
include hl ha hb h hf hx in
lemma graph_mean (z : Flag I) (v : NZ) :
    Integrable (fun x => linear s (Wz m n χ κ β) ℓ L z v (pulled T x)) Q ∧
    |graphMean s T Q (Wz m n χ κ β) ℓ L z v| ≤
      (10*A*ℓ+4*B)*Vibration.wt n v*(C*Pinned.H M+C*Pinned.H M) := by
  have h₁ (w : Flag I) : Measurable (fun x => Intrinsic.read (pulled T x) w) := by
    simp_rw [← view_eq s]; fun_prop
  exact work_mean s hl ha hb h hf z v (h₁ z) (h₁ _) (read_mean hx _) (read_mean hx _)

include hl ha hb h hf hx hm in
lemma error_bound (z : Flag I) (v : NZ) :
    error s T Q m n χ κ β ℓ L M z v ≤ (10*A*ℓ+4*B)*Vibration.wt n v*(4*C*Pinned.H M) := by
  rw [error]
  exact ((le_abs_self _).trans (abs_sub _ _)).trans
    ((add_le_add (periodic_size s hl ha hb h hf hm z v)
      (graph_mean s hl ha hb h hf hx z v).2).trans_eq (by ring))

include hl ha hb h hf hx hm in
theorem error_sum :
    -(∫ x, first s (Wz m n χ κ β) ℓ L M (pulled T x) ∂Q) -
      prediction s m n χ κ β ℓ L M =
      1/12 * ∑ z, ∑ v ∈ cut M, error s T Q m n χ κ β ℓ L M z v := by
  let W := Wz m n χ κ β
  have h₁ (z : Flag I) (v : NZ) (_ : v ∈ cut M) := (graph_mean s hl ha hb h hf hx z v).1
  have h₂ (z : Flag I) (_ : z ∈ univ) := integrable_finsetSum _ (h₁ z)
  have eq : (∫ x, first s W ℓ L M (pulled T x) ∂Q) =
      1/12 * ∑ z, ∑ v ∈ cut M, graphMean s T Q W ℓ L z v := by
    unfold first W
    rw [integral_const_mul,integral_finsetSum univ h₂]
    congr 1
    exact sum_congr rfl fun z _ => integral_finsetSum _ (h₁ z)
  rw [eq,prediction_eq s hl ha hb h hf hm]
  simp only [error,sum_sub_distrib,W]
  ring

omit [Fintype I] in
include hl ha hb h hf hm in
lemma test_periodic (z : Flag I) (S : Finset (Site × NZ)) :
    (∫ x, testWork s z (Wz m n χ κ β) ℓ L S (sample (periodicMap M) x)
      ∂prob (Vibration.energy m n χ κ β ℓ M)) =
    ∑ i ∈ S, periodicMean s m n χ κ β ℓ L M (Gap.move s i.1 z) i.2 := by
  unfold testWork sample
  rw [integral_finsetSum S fun i _ =>
    (periodic_sample s hl ha hb h hf hm (Gap.move s i.1 z) i.2 i.1).1]
  exact sum_congr rfl fun i _ =>
    (periodic_sample s hl ha hb h hf hm (Gap.move s i.1 z) i.2 i.1).2

variable {S : Finset (Site × NZ)} {z : Flag I}

omit [NeZero M] in
include hl ha hb h hf hx in
lemma test_graph (he : ∀ i ∈ S, Gap.move s i.2.1 (Gap.move s i.1 z) =
    Gap.move s (i.1+i.2.1) z) :
    (∫ x, testWork s z (Wz m n χ κ β) ℓ L S (sample (chartMap s z T) x) ∂Q) =
    ∑ i ∈ S, graphMean s T Q (Wz m n χ κ β) ℓ L (Gap.move s i.1 z) i.2 := by
  have eq (x) : testWork s z (Wz m n χ κ β) ℓ L S (sample (chartMap s z T) x) =
      ∑ i ∈ S, linear s (Wz m n χ κ β) ℓ L (Gap.move s i.1 z) i.2 (pulled T x) := by
    refine sum_congr rfl fun i hi => ?_
    rw [linear,he i hi,sample,sample,chartMap_apply,chartMap_apply]
  simp_rw [eq]
  exact integral_finsetSum S fun i _ => (graph_mean s hl ha hb h hf hx _ _).1

set_option maxHeartbeats 750000 in
include hl ha hb h hf hx hm in
theorem patch_error [IsProbabilityMeasure Q] (K : I → Prop)
    (hn : 2 < n) (hj : 1 ≤ j) (hM : 16*j ≤ M) (hS : inside M j S)
    (he : ∀ i ∈ S, Gap.move s i.2.1 (Gap.move s i.1 z) = Gap.move s (i.1+i.2.1) z)
    {F : (Tor M → Plane) → ℝ} (ht : 0 < t) (hc : 0 < c)
    (hk : Euclidean.SmoothEnergy (Euclidean.lift (potential F t)))
    (hg : ∀ x v, c*gradSq v ≤ F (x+v)+F (x-v)-2*F x)
    (htor : potential F t = Vibration.energy m n χ κ β ℓ M)
    (hQ : MemLp id 2 Q) (hz : centered Q) (hz' : centered (prob (potential F t)))
    {μ : Measure (Vec (dim J) × Vec (dim (Tor M)))}
    (hμ : Coupled Q (prob (potential F t)) μ)
    (hG : Mean μ (fun x => Pressure.G (Gap.box j) (gapField (chartMap s z T) Prod.fst Prod.snd x)) D) :
    ∑ i ∈ S, error s T Q m n χ κ β ℓ L M (Gap.move s i.1 z) i.2 ≤
      gradPrice n ℓ A B*D+4*C+localPrice n A B c C*Pinned.H M*bill s z K ℓ n S := by
  have h₁ (i) : Mean Q (fun x => ‖chartMap s z T i x‖^2) (C*Pinned.H M) := by
    simp only [chartMap_apply,read_norm]; exact hx _
  have h₂ (i) : Mean (prob (potential F t)) (fun x => ‖periodicMap M i x‖^2) (C*Pinned.H M) := by
    rw [htor]
    have h' := Pressure.sample_integrable hm (MeasurePreserving.id (prob (Vibration.energy m n χ κ β ℓ M)))
      (hm.site (offset M i)).int
    refine ⟨h',?_⟩
    rw [Euclidean.unpack_integral hm,div_le_iff₀ hm.pos]
    change (∫ x, ‖(pack (Tor M)).symm (pack (Tor M) x) (offset M i)‖^2 ∂_) ≤ _
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    exact (hm.site _).le
  have h₃ := patch_mean s z K hn hl ha hb h hf hj hM hS ht hc hk hg
    (htor.symm ▸ hm) hQ hz hz' (Euclidean.Couple.fst_mp hμ) (Euclidean.Couple.snd_mp hμ) h₁ h₂ hG
  rw [htor,test_periodic s hl ha hb h hf hm,test_graph s hl ha hb h hf hx he,
    ← sum_sub_distrib] at h₃
  exact h₃

end LJ.Exp.Atlas.Replacement
