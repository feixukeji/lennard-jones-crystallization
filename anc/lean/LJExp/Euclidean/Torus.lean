import LJExp.Euclidean.Asymptote

/-! # The reference torus throughout the mass comparison

Inversion about each site kills the corresponding part of any linear
observable. Thus the zero tilt minimises at every positive mass.
-/

open MeasureTheory Filter Set
open scoped Classical
noncomputable section
namespace LJ.Exp.Euclidean
open LJ Vibration Deformation Pinned

variable {M : ℕ} [NeZero M] {m n κ β ℓ t c C tp : ℝ} {χ : ℝ → ℝ}

lemma min_zero {K : (Tor M → Plane) → ℝ}
    (hc : Continuous K) (hk : ∀ x, 0 ≤ K x)
    (hi : ∀ i x, K (Vibration.reflect i x) = K x) (ht : 0 < t) : minimum (massive K t) 0 := by
  intro B
  let J := massive K t
  have h := massive_cont hc t
  have h₀ := massive_ge hk t
  let L := fun i => (B.comp (ContinuousLinearMap.single ℝ (fun _ => Plane) i)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Tor M => Plane) i)
  have e (u) : ∑ i, L i u = B u := by
    simp only [L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,← map_sum]
    congr 1
    ext i : 1
    simp [ContinuousLinearMap.single_apply,Pi.single_apply]
  have he (i) (u : Tor M → Plane) : J (Vibration.reflect i u) = J u := by
    have hh : squares (Vibration.reflect i u) = squares u :=
      Fintype.sum_equiv (Equiv.subLeft (i+i)) _ _ fun j => by simp [Vibration.reflect]
    simp only [J,massive,hi,hh]
  have z (i) : ∫ x, tilt J 0 x * L i x = 0 := by
    have hz (x : Tor M → Plane) : L i (Vibration.reflect i x) = -L i x := by
      change B.comp _ (Vibration.reflect i x i) = -(B.comp _ (x i))
      rw [Vibration.reflect,add_sub_cancel_right,map_neg]
    have hs := integral_reflect i (fun x => tilt J 0 x * L i x)
    simp only [hz,tilt,he,mul_neg,integral_neg,zero_apply] at hs ⊢
    linarith
  have zero : ∫ x, tilt J 0 x * B x = 0 := by
    have he' : (fun x => tilt J 0 x * B x) =
        fun x => ∑ i, tilt J 0 x * L i x := by
      funext x; rw [← Finset.mul_sum,e]
    rw [he',integral_finsetSum _ (fun i _ => (tilt_derivative (B := 0) h ht h₀ (L i)).1)]
    exact Finset.sum_eq_zero fun i _ => z i
  have h₁ := tilt_int h ht h₀ 0
  have h₂ := (tilt_derivative (B := 0) h ht h₀ B).1
  have h₃ := integral_mono (h₁.sub' h₂) (tilt_int h ht h₀ B) (fun x => by
    change tilt J 0 x - tilt J 0 x * B x ≤ tilt J B x
    have g := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-B x)) (Real.exp_pos (-J x)).le
    rw [← Real.exp_add,← neg_add] at g
    simp only [tilt,zero_apply,add_zero]
    linarith only [g])
  unfold J at zero
  rw [integral_sub h₁ h₂,zero,sub_zero] at h₃
  exact h₃

lemma torus_potential (hχ : IsCutoff χ) (hκ : 0 < κ) (hk : κ ≤ 1/8)
    (hb : 0 < β) (hl : 0 < ℓ) (ht : 0 < t)
    (h : ∀ u, 0 ≤ Kper m n χ κ β ℓ M u) :
    potential (Kper m n χ κ β ℓ M) t = massive (Kper m n χ κ β ℓ M) t := by
  have hz := min_zero (continuous_Kper m n hχ hκ hk hb hl M) h (fun i u => by
    have hs : massSq (Vibration.reflect i u) = massSq u :=
      Fintype.sum_equiv (Equiv.subLeft (i+i)) _ _ fun j => by simp [Vibration.reflect]
    simpa only [Vibration.energy,hs,add_left_inj] using energy_reflect m n χ κ β ℓ i u) ht
  funext x; rw [potential,best,ite_eq_left hz,zero_apply,add_zero]

lemma torus_value (hχ : IsCutoff χ) (hκ : 0 < κ) (hk : κ ≤ 1/8)
    (hb : 0 < β) (hl : 0 < ℓ) (h : ∀ u, 0 ≤ Kper m n χ κ β ℓ M u) :
    value (Kper m n χ κ β ℓ M) (mass M/2) / (M:ℝ)^2 = Vibration.free m n χ κ β ℓ M := by
  have e : massive (Kper m n χ κ β ℓ M) (mass M/2) = Vibration.energy m n χ κ β ℓ M := by
    funext x; rw [massive,Vibration.energy,div_mul_eq_mul_div]; rfl
  rw [value,torus_potential hχ hκ hk hb hl (half_pos (mass_pos M)) h,e]
  rfl

lemma torus_contDiff (m n : ℝ) (hχ : IsCutoff χ) (hκ : 0 < κ) (hk : κ ≤ 1/8)
    (hb : 0 < β) (hl : 0 < ℓ) (M : ℕ) [NeZero M] :
    ContDiff ℝ 2 (Kper m n χ κ β ℓ M) := by
  rw [funext (Kper_eq m n χ κ β ℓ M)]
  exact contDiff_const.mul (ContDiff.sum fun v _ => ContDiff.sum fun i _ =>
    (smooth_bond m n hχ hκ hk hb (Low.triPoint_ne_zero hl v.2)).comp
      (show ContDiff ℝ 2 (fun u : Tor M → Plane => diff u v.1 i) by unfold diff; fun_prop))

variable {I : Type} [Fintype I] {K : (I → Plane) → ℝ}

lemma smooth_potential (hc : ContDiff ℝ 2 K) (ht : 0 < t)
    (hs : ∀ x y, 0 ≤ K (x+y)+K (x-y)-2*K x ∧ K (x+y)+K (x-y)-2*K x ≤ C*squares y) :
    SmoothEnergy (lift (potential K t)) := by
  have sm : ContDiff ℝ 2 (massive K t) := hc.add (contDiff_const.mul
    (ContDiff.sum fun i _ => (show ContDiff ℝ 2 (fun v : I → Plane => v i) by fun_prop).norm_sq ℝ))
  have h : SmoothEnergy (lift (massive K t)) := by
    refine lift_smooth (a := 2*t) (b := C+2*t) sm (mul_pos (by norm_num) ht) (fun x y => ?_)
    rw [massive_second]
    change 2*t*squares y ≤ _ ∧ _ ≤ (C+2*t)*squares y
    constructor <;> linarith only [(hs x y).1,(hs x y).2]
  exact smooth_tilt h ((best K t).comp (pack I).symm.toContinuousLinearMap)

theorem torus_laws (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η c C : ℝ, 0 < κ₀ ∧ 0 < η ∧ η ≤ 1/2 ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] {κ β r : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < β →
        r ∈ Icc (1-η) tp →
        let F := Kper m n χ κ β (ell m n r) M
        value F (mass M/2) / (M:ℝ)^2 = Vibration.free m n χ κ β (ell m n r) M ∧
        (∀ x, 0 ≤ F x ∧ F x ≤ C*squares x) ∧
        (∀ x y, c*gradSq y ≤ F (x+y)+F (x-y)-2*F x) ∧
        ∀ t, 0 < t →
          potential F t = massive F t ∧ SmoothEnergy (lift (massive F t)) ∧
          Moments (massive F t) (32*Real.exp 1^2*(2/t)) := by
  obtain ⟨k₁,e₁,c₁,C₁,hk₁,hk₈,he₁,he,hc₁,hC₁,h₁⟩ := torus_coercive hn hm hχ htp
  obtain ⟨k₂,e₂,c₂,C₂,hk₂,_,he₂,_,hc₂,hC₂,h₂⟩ := torus_strong hn hm hχ htp
  refine ⟨min k₁ k₂,min e₁ e₂,c₂,C₁*8,lt_min hk₁ hk₂,lt_min he₁ he₂,
    (min_le_left _ _).trans he,hc₂,by positivity,?_⟩
  filter_upwards [h₁,h₂] with M hK hS
  intro inst κ β r hk hk' hb hr F
  obtain ⟨hk',hk''⟩ := le_min_iff.mp hk'
  have hr₁ : r ∈ Icc (1-e₁) tp := ⟨(sub_le_sub_left (min_le_left _ _) _).trans hr.1,hr.2⟩
  have hr₂ : r ∈ Icc (1-e₂) tp := ⟨(sub_le_sub_left (min_le_right _ _) _).trans hr.1,hr.2⟩
  have hl := ell_pos hn hm (by linarith [hr₁.1] : 0 < r)
  have h₀ (x) : 0 ≤ F x :=
    (mul_nonneg hc₁.le (gradSq_nonneg x)).trans (hK hk hk' hb hr₁ x).1
  have h₃ (x y) : 0 ≤ F (x+y)+F (x-y)-2*F x :=
    (mul_nonneg hc₂.le (gradSq_nonneg y)).trans (hS hk hk'' hb hr₂ x y).1
  refine ⟨torus_value hχ hk (hk'.trans hk₈) hb hl h₀,
    fun x => ⟨h₀ x,(hK hk hk' hb hr₁ x).2.trans ((mul_le_mul_of_nonneg_left
      (Reference.grad_le x) hC₁.le).trans_eq (mul_assoc _ _ _).symm)⟩,
    fun x y => (hS hk hk'' hb hr₂ x y).1,fun t ht => ?_⟩
  have e := torus_potential hχ hk (hk'.trans hk₈) hb hl ht h₀
  have sm := torus_contDiff m n hχ hk (hk'.trans hk₈) hb hl M
  refine ⟨e,?_⟩
  change SmoothEnergy (lift (massive (Kper m n χ κ β (ell m n r) M) t)) ∧ _
  unfold F
  rw [← e]
  exact ⟨smooth_potential (C := C₂*8) sm ht (fun x y =>
    ⟨h₃ x y,(hS hk hk'' hb hr₂ x y).2.trans ((mul_le_mul_of_nonneg_left
      (Reference.grad_le y) hC₂.le).trans_eq (mul_assoc _ _ _).symm)⟩),
    potential_moments sm.continuous h₀ h₃ ht⟩

end LJ.Exp.Euclidean
