import LJExp.Pinned.Embed

/-! # Relabelling the free coordinates and changing the common frame -/

open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Pinned
open LJ Vibration

variable {I : Type} [Fintype I] {M N R : ℕ} [NeZero M] {z : Fin N → Low.Site}
variable {m n κ β ℓ : ℝ} {χ : ℝ → ℝ}

def active (M : ℕ) (z : Fin N → Low.Site) (e : I ↪ Fin N) (i : Tor M) :=
  ∃ j, addr M z (e j) = i

/-- Every offset up to `R/4` from a free site is present, with displacement
zero if that site is pinned. There is no requirement on the shape. -/
def filled (R : ℕ) (z : Fin N → Low.Site) (e : I ↪ Fin N) :=
  ∀ i : I, ∀ v ∈ cut R, ∃ j, z j - z (e i) = v.1

omit [Fintype I] [NeZero M] in
lemma active_occupied (M : ℕ) (z : Fin N → Low.Site) (e : I ↪ Fin N) :
    ∀ i, active M z e i → occupied M z i := by
  rintro _ ⟨i,rfl⟩; exact ⟨e i,rfl⟩

omit [Fintype I] [NeZero M] in
lemma filled_collar (M : ℕ) {e : I ↪ Fin N} (h : filled R z e) :
    collar (active M z e) (occupied M z) R := by
  rintro v hv _ ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := h i v hv
  exact ⟨j, by rw [← hj,addr_sub]⟩

omit [Fintype I] in
def freeEquiv (e : I ↪ Fin N) (h : Function.Injective (addr M z)) :
    I ≃ Subtype (active M z e) :=
  Equiv.ofInjective (fun i => addr M z (e i)) (h.comp e.injective)

lemma active_count (e : I ↪ Fin N) (h : Function.Injective (addr M z)) :
    count (active M z e) = Fintype.card I := by
  unfold count; rw [Fintype.card_congr (freeEquiv e h).symm]

lemma pin_count (e : I ↪ Fin N) (h : Function.Injective (addr M z)) :
    ∑ i, pin (active M z e) (occupied M z) i = (N:ℝ) - Fintype.card I := by
  let P := active M z e
  let Q := occupied M z
  let f := fun i => if P i then (1:ℝ) else 0
  let g := fun i => if Q i then (1:ℝ) else 0
  have hf : (Fintype.card I : ℝ) = ∑ i, f i := by
    rw [← active_count e h]
    have h₁ (i : Subtype P) : f i.1 = 1 := ite_eq_left i.2
    have h₂ (i : Subtype (outside P)) : f i.1 = 0 := ite_eq_right i.2
    rw [← Fintype.sum_subtype_add_sum_subtype P f]
    simp only [h₁,h₂,sum_const,card_univ,nsmul_eq_mul,mul_one,mul_zero,add_zero]
    rfl
  have hg : (N:ℝ) = ∑ i, g i := by
    have e₁ := Fintype.sum_of_injective _ h (fun _ => (1:ℝ)) g
      (fun i hi => ite_eq_right hi) (fun i => (ite_eq_left (Set.mem_range_self i)).symm)
    simpa using e₁
  rw [hg,hf,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  change pin P Q i = g i - f i
  by_cases hi : P i
  · have hj : Q i := active_occupied _ _ _ i hi
    simp [pin,g,f,hi,hj]
  · simp [pin,g,f,hi]

lemma has_outside (e : I ↪ Fin N) (h : Function.Injective (addr M z))
    (hk : Fintype.card I < N) : Nonempty (Subtype (outside (active M z e))) := by
  by_contra! he
  have hc := count_add (active M z e)
  rw [active_count e h] at hc
  have h₁ : N ≤ M ^ 2 := by simpa only [Fintype.card_fin,card_tor] using
    Fintype.card_le_of_injective _ h
  have h₂ : (Fintype.card I : ℝ) < (M:ℝ)^2 := by exact_mod_cast hk.trans_le h₁
  simp only [count,Fintype.card_eq_zero, Nat.cast_zero,add_zero] at hc
  exact h₂.ne hc

lemma frame (m n : ℝ) (χ : ℝ → ℝ) (κ β : ℝ) (U : Plane ≃ₗᵢ[ℝ] Plane) (z d : Plane) :
    Wz m n χ κ β (U z) (U d) = Wz m n χ κ β z d := by
  have he (s : ℝ) : ‖U z + s • U d‖ = ‖z + s • d‖ := by
    rw [← map_smul,← map_add,U.norm_map]
  simp only [Wz,Lz,he,U.norm_map]

def pull {J : Type} [Fintype J] (a : I ≃ J) (U : Plane ≃ₗᵢ[ℝ] Plane) :
    (I → Plane) →L[ℝ] (J → Plane) :=
  ContinuousLinearMap.pi fun j => U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (a.symm j))

lemma pull_integral {J : Type} [Fintype J] (a : I ≃ J) (U : Plane ≃ₗᵢ[ℝ] Plane)
    (g : (J → Plane) → ENNReal) :
    (∫⁻ x, g (pull a U x)) = ∫⁻ y, g y := by
  let r := MeasurableEquiv.piCongrLeft (fun _ : J => Plane) a
  let s := MeasurableEquiv.piCongrRight fun _ : I => U.symm.toMeasurableEquiv
  have hr : MeasurePreserving r := volume_measurePreserving_piCongrLeft _ _
  have hs : MeasurePreserving s := volume_preserving_pi fun _ => U.symm.measurePreserving
  rw [hr.lintegral_map_equiv,hs.lintegral_map_equiv (fun x => g (r x))]
  refine lintegral_congr fun x => congrArg g ?_
  funext j
  obtain ⟨i,rfl⟩ := a.surjective j
  have he : r (s x) (a i) = s x i :=
    Equiv.piCongrLeft_apply_apply (P := fun _ : J => Plane) a (s x) i
  rw [he]
  change U.symm (x (a.symm (a i))) = U.symm (x i)
  rw [a.symm_apply_apply]

/-- Compatibility with the injection `T` of `Comparison.class_bound`.
The tilt changes coordinates along with the free displacements. -/
lemma actual_integral (hz : Function.Injective z) (hfit : fits M z) (e : I ↪ Fin N)
    (T : (I → Plane) →L[ℝ] (Fin N → Plane)) (hT : ∀ x i, T x (e i) = x i)
    (h₀ : ∀ x j, j ∉ Set.range e → T x j = 0)
    {Y : Fin N → Plane} (U : Plane ≃ₗᵢ[ℝ] Plane)
    (hy : ∀ i j, Y i - Y j = U (triPoint ℓ (z i-z j)))
    (L : Field (active M z e) →L[ℝ] ℝ) :
    let P := active M z e
    let B := L.comp (pull (freeEquiv e (addr_inj hz hfit)) U)
    (∫⁻ v, ee (-(Comparison.vibrationEnergy m n χ κ β Y (T v) + B v))) =
    ∫⁻ x, ee (-(cutEnergy m n χ κ β ℓ P (holes P (occupied M z)) x + L x)) := by
  intro P B
  let a := freeEquiv e (addr_inj hz hfit)
  rw [← pull_integral a U]
  refine lintegral_congr fun v => ?_
  let x := pull a U v
  have hx (j : Fin N) : T v j = U (extend P x (addr M z j)) := by
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      rw [hT,extend_in P x _ (show P (addr M z (e i)) from ⟨i,rfl⟩)]
      change v i = U (U.symm (v (a.symm (a i))))
      rw [a.symm_apply_apply,U.apply_symm_apply]
    · have he : ¬P (addr M z j) := by
        rintro ⟨i,hi⟩
        exact hj ⟨i,addr_inj hz hfit hi⟩
      rw [h₀ v j hj, extend_out P x _ he, map_zero]
  rw [cut_eq hz hfit (active_occupied M z e)]
  have he : Comparison.vibrationEnergy m n χ κ β Y (T v) =
      Comparison.vibrationEnergy m n χ κ β (triPoint ℓ ∘ z) (extend P x ∘ addr M z) := by
    simp only [Comparison.vibrationEnergy,hy,hx,← map_sub,frame,Low.triPoint_sub',
      Function.comp_apply]
  rw [he]
  rfl

end LJ.Exp.Pinned
