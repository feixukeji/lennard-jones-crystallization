import LJExp.Atlas.Replacement.Means

/-! # Translating periodic expectations to any initial site -/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Replacement
open LJ Deformation Vibration Transport
open LJ.Low (Site)
open Labels (Flag Stars)
open LJ.Exp.Euclidean (Vec dim pack potential prob)

variable {M : ℕ} [NeZero M] {m n κ β ℓ A B c : ℝ} {χ : ℝ → ℝ}
  {I : Type} {y : I → Plane} {q : ℝ} {P : I → Prop}
  (s : Stars P q y) {L : Response}

lemma translation {T : (Tor M → Plane) → ℝ} (he : ∀ t u, T (tr t u) = T u)
    {g : (Tor M → Plane) → ℝ} (hi : ∀ t, Integrable (fun u => g (tr t u)) (Pinned.density T))
    (a b : Tor M) :
    (∫ u, g (tr a u) ∂Pinned.density T) = ∫ u, g (tr b u) ∂Pinned.density T := by
  have h (x y : Tor M) : (∫ u, g (tr x u) ∂Pinned.density T) ≤
      ∫ u, g (tr y u) ∂Pinned.density T := by
    have e (z : Tor M) (u : Tor M → Plane) : ∑ i, g (tr z (tr i u)) = ∑ i, g (tr i u) := by
      refine Fintype.sum_equiv (Equiv.addLeft z) _ _ fun i => congrArg g ?_
      ext1 j; simp [tr,add_assoc]
    have h₁ := Pinned.shift_mean he ((hi y).sub' (hi x)) (fun u => by
      rw [sum_sub_distrib,e,e,sub_self])
    rwa [integral_sub (hi y) (hi x),sub_nonneg] at h₁
  exact le_antisymm (h _ _) (h _ _)

def atSite (W : Plane → Plane → ℝ) (ℓ : ℝ) (L : Response) (z : Flag I) (v : NZ)
    (a : Tor M) (u : Tor M → Plane) := work s W ℓ L z v (u a) (u (a+offset M v.1))

def periodicMean (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ) (L : Response)
    (M : ℕ) [NeZero M] (z : Flag I) (v : NZ) :=
  Pinned.average (Vibration.energy m n χ κ β ℓ M)
    (atSite s (Wz m n χ κ β) ℓ L z v (0 : Tor M))

variable (hl : 0 < ℓ) (ha : 0 ≤ A) (hb : 0 ≤ B)
  (h : Expansion (Wz m n χ κ β) n ℓ A L) (hf : Forces (Wz m n χ κ β) n ℓ B)
  (hm : Pinned.Moments (Vibration.energy m n χ κ β ℓ M) c)

include hl ha hb h hf hm in
lemma periodic_integrable (z : Flag I) (v : NZ) (a : Tor M) :
    Integrable (atSite s (Wz m n χ κ β) ℓ L z v a)
      (Pinned.density (Vibration.energy m n χ κ β ℓ M)) :=
  (work_mean s hl ha hb h hf z v (measurable_pi_apply a) (measurable_pi_apply _)
    (hm.site _) (hm.site _)).1

include hl ha hb h hf hm in
lemma periodic_eq (z : Flag I) (v : NZ) (a : Tor M) :
    let T := Vibration.energy m n χ κ β ℓ M
    Pinned.average T (atSite s (Wz m n χ κ β) ℓ L z v a) =
      periodicMean s m n χ κ β ℓ L M z v := by
  intro T
  let f := atSite s (Wz m n χ κ β) ℓ L z v (0 : Tor M)
  have he (t u) : T (tr t u) = T u := by
    have e : T = torusK m n χ κ β ℓ (100/M) (M := M) := by
      funext x; unfold T; rw [Vibration.energy,mass_eq]; rfl
    rw [e,torusK_tr]
  have e (a : Tor M) (x) : f (tr a x) = atSite s (Wz m n χ κ β) ℓ L z v a x := by
    unfold f atSite; simp only [tr,zero_add,add_comm a]
  have hi (t) : Integrable (fun u => f (tr t u)) (Pinned.density T) := by
    simp_rw [e]; exact periodic_integrable s hl ha hb h hf hm z v t
  have H := translation he hi a 0
  simp only [e] at H
  exact congrArg (· / Pinned.part T) H

include hl ha hb h hf hm in
lemma periodic_sample (z : Flag I) (v : NZ) (a : Site) :
    let T := Vibration.energy m n χ κ β ℓ M
    let f := fun x => work s (Wz m n χ κ β) ℓ L z v
      (periodicMap M a x) (periodicMap M (a+v.1) x)
    Integrable f (prob T) ∧ (∫ x, f x ∂prob T) = periodicMean s m n χ κ β ℓ L M z v := by
  intro T f
  let g := atSite s (Wz m n χ κ β) ℓ L z v (offset M a)
  have hi := periodic_integrable s hl ha hb h hf hm z v (offset M a)
  have e : f = fun x => g ((pack (Tor M)).symm x) := by
    funext x
    unfold f g atSite periodicMap
    rw [offset_add]; rfl
  rw [e]
  have mp := MeasurePreserving.id (prob T)
  exact ⟨Pressure.sample_integrable hm mp hi,
    (Pressure.sample_integral hm mp g (by
      apply (work_cont s h hl hf z v).measurable.comp
        (show Measurable (fun u : Tor M → Plane => (u (offset M a),u (offset M a+offset M v.1)))
          by fun_prop))).trans (periodic_eq s hl ha hb h hf hm z v _)⟩

include hl ha hb h hf hm in
lemma periodic_size (z : Flag I) (v : NZ) :
    |periodicMean s m n χ κ β ℓ L M z v| ≤ (10*A*ℓ+4*B)*Vibration.wt n v*(2*c) := by
  have h' := (work_mean s hl ha hb h hf z v (measurable_pi_apply (0 : Tor M))
    (measurable_pi_apply (0+offset M v.1)) (hm.site _) (hm.site _)).2
  rw [periodicMean,Pinned.average,abs_div,abs_of_pos hm.pos,div_le_iff₀ hm.pos]
  exact h'.trans_eq (by ring)

variable [Fintype I]

include hl ha hb h hf hm in
lemma prediction_eq :
    prediction s m n χ κ β ℓ L M = -(1/12:ℝ) *
      ∑ z, ∑ v ∈ cut M, periodicMean s m n χ κ β ℓ L M z v := by
  let T := Vibration.energy m n χ κ β ℓ M
  let W := Wz m n χ κ β
  have h₁ (v : NZ) (i : Tor M) (z : Flag I) : Integrable (atSite s W ℓ L z v i) (Pinned.density T) :=
    periodic_integrable s hl ha hb h hf hm z v i
  have e (v : NZ) (i : Tor M) : Pinned.average T
      (fun u => ∑ z, atSite s W ℓ L z v i u) = ∑ z, periodicMean s m n χ κ β ℓ L M z v := by
    rw [Pinned.average,integral_finsetSum _ (fun z _ => h₁ v i z),sum_div]
    exact sum_congr rfl fun z _ => periodic_eq s hl ha hb h hf hm z v i
  have i₁ (v) (i) := integrable_finsetSum univ (fun z _ => h₁ v i z)
  have i₂ (v) := integrable_finsetSum univ (fun i _ => i₁ v i)
  have e₁ : Pinned.average T (periodicWork s W ℓ L) =
      ∑ v ∈ cut M, ∑ i : Tor M, ∑ z, periodicMean s m n χ κ β ℓ L M z v := by
    change Pinned.average T (fun u => ∑ v ∈ cut M, ∑ i : Tor M, ∑ z, atSite s W ℓ L z v i u) = _
    rw [Pinned.average,integral_finsetSum _ (fun v _ => i₂ v),sum_div]
    refine sum_congr rfl fun v _ => ?_
    rw [integral_finsetSum _ (fun i _ => i₁ v i),sum_div]
    exact sum_congr rfl fun i _ => e v i
  rw [prediction,e₁]
  simp only [sum_const,card_univ,card_tor,nsmul_eq_mul,Nat.cast_pow,← mul_sum]
  rw [sum_comm]
  have hM : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos _
  field_simp

end LJ.Exp.Atlas.Replacement
