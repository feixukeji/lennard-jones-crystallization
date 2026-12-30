import LJExp.Atlas.Pressure.BlockTrace

/-! # Site traces, translation invariance, and the signed tile discrepancy -/

open Finset MeasureTheory
open scoped Classical RealInnerProductSpace ENNReal
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation LJ.Exp.Euclidean Pinned
open LJ.Low (Site)
open Labels (Stars Flag)

variable {I J : Type} [Fintype I] [Fintype J] {K : I → Prop} {y : I → Plane}
  {q R t a b m n κ β ℓ : ℝ} {M : ℕ} [NeZero M] {χ : ℝ → ℝ}
  {F : (J → Plane) → ℝ} {H : (Tor M → Plane) → ℝ} {μ : Measure (Pair J (Tor M))}

def atSite (F : (J → Plane) → ℝ) (t : ℝ) (i : J) :=
  (∫ x, ‖x i‖^2 ∂density (potential F t)) / part (potential F t)

lemma site_sum (h : Moments (potential F t) a) :
    ∑ i, atSite F t i = Euclidean.trace F t := by
  simp only [atSite,← sum_div,Euclidean.trace,squares,
    integral_finsetSum _ (fun i _ => (h.site i).int)]

lemma site_nn (h : Moments (potential F t) a) (i : J) : 0 ≤ atSite F t i :=
  div_nonneg (integral_nonneg fun _ => sq_nonneg _) h.pos.le

lemma site_eq {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {π : Ω → Vec (dim J)}
    (h : Moments (potential F t) a) (hp : MeasurePreserving π ν (prob (potential F t))) (i : J) :
    Integrable (fun x => ‖sample π x i‖^2) ν ∧
      (∫ x, ‖sample π x i‖^2 ∂ν) = atSite F t i :=
  ⟨sample_integrable h hp (h.site i).int, sample_integral h hp (fun x => ‖x i‖^2) (by fun_prop)⟩

lemma tor_shift (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ t : ℝ) (u : Tor M → Plane) (i : Tor M) :
    massive (Kper m n χ κ β ℓ M) t (fun j => u (i+j)) = massive (Kper m n χ κ β ℓ M) t u := by
  have h : squares (fun j => u (i+j)) = squares u :=
    Equiv.sum_comp (Equiv.addLeft i) (fun j => ‖u j‖^2)
  rw [massive,massive,h,Kper_eq,Kper_eq]
  refine congrArg (fun v : ℝ => 1/2*v + t*squares u) (sum_congr rfl fun v _ => ?_)
  exact Fintype.sum_equiv (Equiv.addLeft i) _ _ fun j => by simp [diff,add_assoc]

lemma tor_site (h : Moments (potential (Kper m n χ κ β ℓ M) t) b)
    (he : potential (Kper m n χ κ β ℓ M) t = massive (Kper m n χ κ β ℓ M) t) (i : Tor M) :
    atSite (Kper m n χ κ β ℓ M) t i = Euclidean.trace (Kper m n χ κ β ℓ M) t/(M:ℝ)^2 := by
  let H := Kper m n χ κ β ℓ M
  let U := potential H t
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (-U x))) :=
    h.cont.neg.rexp.measurable.ennreal_ofReal
  have g (j : Tor M) : atSite H t j = atSite H t i := by
    let e := Equiv.addLeft (i-j)
    let T := MeasurableEquiv.piCongrLeft (fun _ : Tor M => Plane) e.symm
    have hT (u : Tor M → Plane) : T u = fun k => u ((i-j)+k) := by
      funext k
      have a : T u (e.symm (e k)) = u (e k) := Equiv.piCongrLeft_apply_apply
        (P := fun _ : Tor M => Plane) e.symm u (e k)
      rw [Equiv.symm_apply_apply] at a
      exact a
    have hs : (∫ u, (Real.exp (-U (T u))) * ‖T u j‖^2) =
        ∫ u, (Real.exp (-U u)) * ‖u j‖^2 :=
      (volume_measurePreserving_piCongrLeft (fun _ => Plane) e.symm).integral_comp'
        (fun u => Real.exp (-U u) * ‖u j‖^2)
    have eU (u) : U (T u) = U u := by
      unfold U H
      rw [he,hT,tor_shift]
    simp only [eU,show ∀ u, T u j = u i from fun u => by simp [hT]] at hs
    unfold atSite
    change (∫ x, ‖x j‖^2 ∂density U)/part U = (∫ x, ‖x i‖^2 ∂density U)/part U
    simp only [density,integral_withDensity_eq_integral_toReal_smul hm
      (.of_forall fun _ => ENNReal.ofReal_lt_top),ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]
    exact congrArg (· / part U) hs.symm
  have hs : Euclidean.trace H t = (M:ℝ)^2 * atSite H t i := by
    rw [← site_sum h,sum_congr rfl (fun j _ => g j)]
    simp [Tor,ZMod.card,pow_two]
  change atSite H t i = Euclidean.trace H t / (M:ℝ)^2
  have hM : 0 < M := NeZero.pos M
  rw [hs,mul_div_cancel_left₀ _ (by positivity)]

def siteError (T : (J → Plane) →L[ℝ] (I → Plane)) (F : (J → Plane) → ℝ)
    (H : (Tor M → Plane) → ℝ) (t : ℝ) (i : I) :=
  (∫ x, ‖T x i‖^2 ∂density (potential F t)) / part (potential F t) -
    Euclidean.trace H t/(M:ℝ)^2

omit [Fintype I] in
lemma siteError_at (T : (J → Plane) →L[ℝ] (I → Plane)) (e : J ↪ I)
    (hT : ∀ x j, T x (e j) = x j) (F : (J → Plane) → ℝ) (H : (Tor M → Plane) → ℝ)
    (t : ℝ) (j : J) :
    siteError T F H t (e j) = atSite F t j - Euclidean.trace H t/(M:ℝ)^2 := by
  simp only [siteError,hT,atSite]

omit [Fintype I] in
lemma tile_eq (s : Stars (Gap.far K y R) q y) (T : (J → Plane) →L[ℝ] (I → Plane))
    (e : J ↪ I) (he : ∀ i, K i ↔ i ∉ Set.range e) (hT : ∀ x j, T x (e j) = x j)
    (hlock : ∀ x, Labels.Locked K (T x))
    (hp : Coupled (prob (potential F t)) (prob (potential H t)) μ)
    (h : Moments (potential F t) a) (h' : Moments (potential H t) b)
    (hs : ∀ i, atSite H t i = Euclidean.trace H t/(M:ℝ)^2)
    (z : Flag I) (S : Finset Site) :
    let f := fun x => product S (discrepancy s z T M x) (together s z T M x)
    Integrable f μ ∧ (∫ x, f x ∂μ) = ∑ i ∈ S, siteError T F H t (Gap.move s i z).1 := by
  intro f
  let g := fun i (x : Pair J (Tor M)) =>
    ‖T (left x) (Gap.move s i z).1‖^2 - ‖right x (offset M i)‖^2
  have hf : f = fun x => ∑ i ∈ S, g i x := by
    funext x
    refine sum_congr rfl fun i _ => ?_
    simp only [discrepancy,together,Pi.sub_apply,Pi.add_apply,inner_add_right,inner_sub_left,
      real_inner_self_eq_norm_sq,field,norm_read,g,periodic]
    rw [real_inner_comm (right x _)]
    ring
  have hg (i : Site) : Integrable (g i) μ ∧ (∫ x, g i x ∂μ) =
      siteError T F H t (Gap.move s i z).1 := by
    have hu : Integrable (fun x => ‖T x (Gap.move s i z).1‖^2) (density (potential F t)) := by
      by_cases hi : (Gap.move s i z).1 ∈ Set.range e
      · obtain ⟨j,hj⟩ := hi
        simp only [← hj,hT]
        exact (h.site j).int
      simp only [hlock _ _ ((he _).mpr hi),norm_zero,ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true,zero_pow]
      exact integrable_zero _ _ _
    have hx : Integrable (fun x : Pair J (Tor M) => ‖T (left x) (Gap.move s i z).1‖^2) μ :=
      sample_integrable h (Couple.fst_mp hp) hu
    have hy := site_eq h' (Couple.snd_mp hp) (offset M i)
    change Integrable (fun x => ‖right x (offset M i)‖^2) μ ∧
      (∫ x, ‖right x (offset M i)‖^2 ∂μ) = atSite H t (offset M i) at hy
    refine ⟨hx.sub' hy.1,?_⟩
    unfold g siteError
    rw [integral_sub hx hy.1,hy.2,hs]
    exact congrArg (· - Euclidean.trace H t/(M:ℝ)^2) (sample_integral h (Couple.fst_mp hp)
      (fun x => ‖T x (Gap.move s i z).1‖^2) (by fun_prop))
  rw [hf]
  exact ⟨integrable_finsetSum _ (fun i _ => (hg i).1),by
    rw [integral_finsetSum _ (fun i _ => (hg i).1)]
    exact sum_congr rfl fun i _ => (hg i).2⟩

end LJ.Exp.Atlas.Pressure
