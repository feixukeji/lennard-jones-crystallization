import LJExp.Atlas.Pressure.Short

/-! # Differentiating the two energies and isolating the common part -/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation LJ.Exp.Euclidean
open Labels (Flag Stars)

variable {I J : Type} [Fintype I] [Fintype J] {P K : I → Prop} {y : I → Plane} {q R : ℝ}
  {M L N : ℕ} [NeZero M] {κ β ℓ : ℝ} {χ : ℝ → ℝ}

def torInc (M : ℕ) (i : Tor M) (v : LJ.Low.Site) : (Tor M → Plane) →L[ℝ] Plane :=
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Tor M => Plane)
  p (i + offset M v) - p i

variable (m n : ℝ) (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8)
  (hb : 0 < β) (hl : 0 < ℓ)

include hχ hk hk' hb hl in
lemma work_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : NZ) (D : E →L[ℝ] Plane) (x : E) :
    HasFDerivAt (fun x => bond m n χ κ β ℓ v (D x))
      ((fderiv ℝ (bond m n χ κ β ℓ v) (D x)).comp D) x :=
  ((bond_smooth m n hχ hk hk' hb hl v).differentiable (by norm_num) _).hasFDerivAt.comp
    x D.hasFDerivAt

include hχ hk hk' hb hl in
lemma sum_deriv {E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (a : Finset A) (b : Finset B) (v : A → B → NZ)
    (D : A → B → E →L[ℝ] Plane) (x d : E) :
    fderiv ℝ (fun y => c * ∑ i ∈ a, ∑ j ∈ b, bond m n χ κ β ℓ (v i j) (D i j y)) x d =
      c * ∑ i ∈ a, ∑ j ∈ b, work m n χ κ β ℓ (v i j) (D i j x) (D i j d) := by
  have hd := (HasFDerivAt.fun_sum (u := a) fun i _ =>
    HasFDerivAt.fun_sum (u := b) fun j _ =>
      work_deriv m n hχ hk hk' hb hl (v i j) (D i j) x).const_mul c
  rw [hd.fderiv]
  simp only [smul_apply,smul_eq_mul,_root_.sum_apply]
  rfl

include hχ hk hk' hb hl in
lemma tor_deriv (x d : Tor M → Plane) :
    fderiv ℝ (Kper m n χ κ β ℓ M) x d = torWork m n χ κ β ℓ (cut M) x d := by
  rw [funext (Kper_eq m n χ κ β ℓ M)]
  exact sum_deriv m n hχ hk hk' hb hl (1/2) (cut M) univ (fun v _ => v)
    (fun v i => torInc M i v.1) x d

omit [NeZero M] in
include hχ hk hk' hb hl in
lemma graph_deriv (s : Stars P q y) (T : (J → Plane) →L[ℝ] (I → Plane)) (x d : J → Plane) :
    fderiv ℝ (model m n χ κ β ℓ M s T) x d =
    graphWork m n χ κ β ℓ s (cut M) (T x) (T d) := by
  unfold model Intrinsic.energy graphWork
  simp only [← increment_apply]
  exact sum_deriv m n hχ hk hk' hb hl (1/12) univ (cut M) (fun _ v => v)
    (fun r v => (increment s r v.1).comp T) x d

lemma cut_sub {N M : ℕ} (h : N ≤ M) : cut N ⊆ cut M :=
  fun _ hv => mem_cut.mpr ((mem_cut.mp hv).trans (by gcongr))

include hχ hk hk' hb hl in
theorem drive_split {z : Flag I} (s : Stars (Gap.far K y R) q y)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000) (hR : 0 ≤ R)
    (hz : deep K y z.1 (100*(3*L:ℕ)+40))
    (e : J ↪ I) (T : (J → Plane) →L[ℝ] (I → Plane))
    (he : ∀ i, K i ↔ i ∉ Set.range e) (hT : ∀ x j, T x (e j) = x j)
    (ht : ∀ x, Labels.Locked K (T x))
    (E : Chart (Square (3*L)) J)
    (hi : ∀ a, e (E.index a) = (Gap.move s a.1 z).1)
    (hf : ∀ a, E.frame a = (frame (Gap.move s a.1 z)).symm)
    (hM : 16*(3*L) ≤ M) (hN : N ≤ L) (x : Pair J (Tor M))
    {D : LJ.Low.Site → Plane} (hd : supported L D) :
    drive E (torChart hM) (model m n χ κ β ℓ M s T) (Kper m n χ κ β ℓ M) x (restrict _ D) =
      1/2 * (localWork m n χ κ β ℓ N L (field s z (T (left x))) D -
        localWork m n χ κ β ℓ N L (periodic M (right x)) D) +
      graphWork m n χ κ β ℓ s (cut M \ cut N) (T (left x)) (T (E.put (restrict _ D))) -
      torWork m n χ κ β ℓ (cut M \ cut N) (right x) (embed hM D) := by
  have hsub := cut_sub (show N ≤ M by omega)
  have g (X Y : I → Plane) : graphWork m n χ κ β ℓ s (cut M \ cut N) X Y =
      graphWork m n χ κ β ℓ s (cut M) X Y - graphWork m n χ κ β ℓ s (cut N) X Y := by
    simp only [graphWork,sum_sdiff_eq_sub hsub,sum_sub_distrib,mul_sub]
  have t (X Y : Tor M → Plane) : torWork m n χ κ β ℓ (cut M \ cut N) X Y =
      torWork m n χ κ β ℓ (cut M) X Y - torWork m n χ κ β ℓ (cut N) X Y := by
    simp only [torWork,sum_sdiff_eq_sub hsub,mul_sub]
  simp only [drive,sub_apply,ContinuousLinearMap.comp_apply,
    graph_deriv m n hχ hk hk' hb hl,tor_deriv m n hχ hk hk' hb hl,g,t,embed]
  rw [graph_match s hs hq hR hz e T he hT ht E hi hf m n hχ hk hk' hb hl hN _ hd,
    tor_match m n χ κ β ℓ hM hN _ hd]
  ring

end LJ.Exp.Atlas.Pressure
