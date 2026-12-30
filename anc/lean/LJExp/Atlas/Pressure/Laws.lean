import LJExp.Atlas.Model
import LJExp.Finite.Exact.Wide.Intrinsic

/-! # Regularity and centred massive laws of the intrinsic model -/

open Filter Set MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation LJ.Exp.Euclidean
open Labels (Flag Stars)

variable {I J : Type} {y : I → Plane} {P K : I → Prop} {q R : ℝ}
  {m n κ β ℓ tp : ℝ} {χ : ℝ → ℝ}

def rotation : ℕ → Plane ≃ₗᵢ[ℝ] Plane
  | 0 => LinearIsometryEquiv.refl ℝ _
  | k+1 => (rotation k).trans Local.rot6

lemma rotation_apply (k : ℕ) (x : Plane) : rotation k x = Local.rp k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rotation,LinearIsometryEquiv.trans_apply,ih]; rfl

def frame (z : Flag I) := rotation (-z.2 : Fin 6).val

lemma read_eq (x : I → Plane) (z : Flag I) : Intrinsic.read x z = frame z (x z.1) :=
  (rotation_apply _ _).symm

lemma norm_read (x : I → Plane) (z : Flag I) : ‖Intrinsic.read x z‖ = ‖x z.1‖ :=
  Local.norm_rp _ _

variable [Fintype I] [Fintype J]
  {T : (J → Plane) →L[ℝ] (I → Plane)}

def increment (s : Stars P q y) (z : Flag I) (v : Low.Site) :
    (I → Plane) →L[ℝ] Plane :=
  let readAt := fun w : Flag I => (frame w).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => Plane) w.1)
  readAt (Gap.move s v z) - readAt z

omit [Fintype I] in
lemma increment_apply (s : Stars P q y) (z : Flag I) (v : Low.Site) (u : I → Plane) :
    increment s z v u = Intrinsic.step s u z v := by
  rw [Intrinsic.step,read_eq,read_eq]; rfl

lemma gradient_scale (s : Stars P q y) (x : I → Plane) (b : ℝ) :
    Intrinsic.gradient s (b • x) = b^2 * Intrinsic.gradient s x := by
  simp only [Intrinsic.gradient,← increment_apply,map_smul,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,← Finset.mul_sum]

lemma square_extend (e : J ↪ I) (he : ∀ i, K i ↔ i ∉ Set.range e)
    (hT : ∀ x i, T x (e i) = x i) (ht : ∀ x, Labels.Locked K (T x)) (x : J → Plane) :
    squares (T x) = squares x := by
  symm
  refine Fintype.sum_of_injective e e.injective _ _ ?_ (fun i => by rw [hT])
  intro i hi
  simp [ht x i ((he i).mpr hi)]

lemma gradient_upper (s : Stars P q y) (u : I → Plane) :
    Intrinsic.gradient s u ≤ 24 * squares u := by
  let f := fun z : Flag I => ‖Intrinsic.read u z‖^2
  have ht : ∑ z, f z = 6 * squares u := by
    simp only [f,norm_read]
    exact Gap.sum_base (fun i => ‖u i‖^2)
  unfold Intrinsic.gradient Intrinsic.step
  refine (Finset.sum_le_sum (s := Finset.univ) fun z _ =>
    norm_sq_sub_le (Intrinsic.read u (Gap.move s (1,0) z)) (Intrinsic.read u z)).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Equiv.sum_comp _ f,ht]
  ring

theorem model_smooth (m n : ℝ) (hχ : IsCutoff χ) (hκ : 0 < κ) (hk : κ ≤ 1/8)
    (hb : 0 < β) (hl : 0 < ℓ) (M : ℕ) (s : Stars P q y)
    (T : (J → Plane) →L[ℝ] (I → Plane)) :
    ContDiff ℝ 2 (model m n χ κ β ℓ M s T) := by
  unfold model Intrinsic.energy
  simp only [← increment_apply]
  exact contDiff_const.mul (ContDiff.sum fun z _ => ContDiff.sum fun v _ =>
    (smooth_bond m n hχ hκ hk hb (Low.triPoint_ne_zero hl v.2)).comp
      ((increment s z v.1).comp T).contDiff)

theorem wide_model_laws (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k η c C R q₀ : ℝ, 0 < k ∧ k ≤ 1/8 ∧ 0 < η ∧ η ≤ 1/2 ∧
    0 < c ∧ 0 < C ∧ 4 ≤ R ∧ 0 < q₀ ∧ q₀ ≤ 1/10000 ∧
    ∀ᶠ M : ℕ in atTop, ∀ {κ β t : ℝ}, 0 < κ → κ ≤ k → 0 < β → t ∈ Icc (1-η) tp →
      ∀ {I J : Type} [Fintype I] [Fintype J] {y : I → Plane} {K : I → Prop} {q : ℝ},
      0 < q → q ≤ q₀ → (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) →
      ∀ (s : Stars (Gap.far K y R) q y) (e : J ↪ I)
        (T : (J → Plane) →L[ℝ] (I → Plane)),
      (∀ i, K i ↔ i ∉ Set.range e) → (∀ x i, T x (e i) = x i) →
      (∀ x, Labels.Locked K (T x)) →
      let F := model m n χ κ β (ell m n t) M s T
      ContDiff ℝ 2 F ∧ (∀ x, 0 ≤ F x ∧ F x ≤ C * squares x) ∧
      (∀ x v, c * Intrinsic.gradient s (T v) ≤ F (x+v)+F (x-v)-2*F x ∧
        F (x+v)+F (x-v)-2*F x ≤ C * squares v) ∧
      ∀ r, 0 < r → SmoothEnergy (Euclidean.lift (potential F r)) ∧
        Pinned.Moments (potential F r) (32*Real.exp 1^2*(2/r)) := by
  obtain ⟨k,η,c,C,hk,hη,hη',hc,hC,R,q₀,hR,hq,-,N,-,hg⟩ :=
    LJ.Exp.Finite.Exact.wide_intrinsic_gap hn hm hχ htp
  refine ⟨min k (1/8),η,c,C*24,R,min q₀ (1/10000),by positivity,min_le_right _ _,hη,hη',hc,
    by positivity,hR,by positivity,min_le_right _ _,?_⟩
  filter_upwards [eventually_ge_atTop N] with M hM
  intro κ β t hκ hκ' hb ht I J instI instJ y K q hq' hq₀ hs s e T he hT ht' F
  have hf : ContDiff ℝ 2 F := model_smooth m n hχ hκ (hκ'.trans (min_le_right _ _)) hb
    (ell_pos hn hm (by linarith [ht.1])) M s T
  have h (x v : J → Plane) :
      (0 ≤ F v ∧ F v ≤ C * 24 * squares v) ∧
      c * Intrinsic.gradient s (T v) ≤ F (x+v)+F (x-v)-2*F x ∧
      F (x+v)+F (x-v)-2*F x ≤ C * 24 * squares v := by
    have hsub : cut N ⊆ cut M := fun _ hv => mem_cut.mpr ((mem_cut.mp hv).trans (by gcongr))
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hg hκ (hκ'.trans (min_le_left _ _)) hb ht hq'
      (hq₀.trans (min_le_left _ _)) hs s (fun _ => cut M) (fun _ => hsub) (T x) (T v) (ht' x) (ht' v)
    have hu := mul_le_mul_of_nonneg_left (gradient_upper s (T v)) hC.le
    rw [square_extend e he hT ht',← mul_assoc] at hu
    simp only [F,model,map_add,map_sub]
    exact ⟨⟨(mul_nonneg hc.le (Intrinsic.gradient_nn _ _)).trans h₁,h₂.trans hu⟩,h₃,h₄.trans hu⟩
  have hp (x v) : 0 ≤ F (x+v)+F (x-v)-2*F x :=
    (mul_nonneg hc.le (Intrinsic.gradient_nn _ _)).trans (h x v).2.1
  exact ⟨hf,fun x => (h x x).1,fun x v => (h x v).2,fun r hr =>
    ⟨smooth_potential hf hr (fun x v => ⟨hp x v,(h x v).2.2⟩),
      potential_moments hf.continuous (fun x => (h x x).1.1) hp hr⟩⟩

theorem model_laws (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k c C R q₀ : ℝ, 0 < k ∧ k ≤ 1/8 ∧ 0 < c ∧ 0 < C ∧ 4 ≤ R ∧ 0 < q₀ ∧ q₀ ≤ 1/10000 ∧
    ∀ᶠ M : ℕ in atTop, ∀ {κ β t : ℝ}, 0 < κ → κ ≤ k → 0 < β → t ∈ Icc 1 tp →
      ∀ {I J : Type} [Fintype I] [Fintype J] {y : I → Plane} {K : I → Prop} {q : ℝ},
      0 < q → q ≤ q₀ → (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) →
      ∀ (s : Stars (Gap.far K y R) q y) (e : J ↪ I)
        (T : (J → Plane) →L[ℝ] (I → Plane)),
      (∀ i, K i ↔ i ∉ Set.range e) → (∀ x i, T x (e i) = x i) →
      (∀ x, Labels.Locked K (T x)) →
      let F := model m n χ κ β (ell m n t) M s T
      ContDiff ℝ 2 F ∧ (∀ x, 0 ≤ F x ∧ F x ≤ C * squares x) ∧
      (∀ x v, c * Intrinsic.gradient s (T v) ≤ F (x+v)+F (x-v)-2*F x ∧
        F (x+v)+F (x-v)-2*F x ≤ C * squares v) ∧
      ∀ r, 0 < r → SmoothEnergy (Euclidean.lift (potential F r)) ∧
        Pinned.Moments (potential F r) (32*Real.exp 1^2*(2/r)) := by
  obtain ⟨k,η,c,C,R,q₀,hk,h₈,hη,_,hc,hC,hR,hq,hq',h⟩ := wide_model_laws hn hm hχ htp
  refine ⟨k,c,C,R,q₀,hk,h₈,hc,hC,hR,hq,hq',?_⟩
  filter_upwards [h] with M hM κ β t ha hb hd ht
  exact hM ha hb hd (show t ∈ Icc (1-η) tp from ⟨by linarith [ht.1],ht.2⟩)

end LJ.Exp.Atlas.Pressure
