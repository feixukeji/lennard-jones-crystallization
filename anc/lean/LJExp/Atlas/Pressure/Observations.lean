import LJExp.Atlas.Pressure.Iteration

/-! # Gradient duality for the actual marginal fields -/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation LJ.Exp.Euclidean
open LJ.Low (Site)
open Labels (Flag Stars)

variable {I J : Type} [Fintype I] [Fintype J] {P K : I → Prop} {y : I → Plane}
  {q R t c a b D : ℝ} {L M : ℕ} [NeZero M] {z : Flag I}

lemma field_gradient (s : Stars (Gap.far K y R) q y)
    (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000) (hR : 0 ≤ R)
    (hz : deep K y z.1 (100*L+40)) (hL : 1 ≤ L) (u : I → Plane) :
    G (Gap.box L) (field s z u) ≤ 12 * Intrinsic.gradient s u := by
  let f := fun a => Gap.move s a z
  have hi : Set.InjOn f (Gap.box L) := by
    intro a ha b hb h
    have e : (⟨a,ha⟩ : Square L) = ⟨b,hb⟩ := injective s hs hq hR hz (congrArg Prod.fst h)
    exact congrArg Subtype.val e
  have h (k : Fin 6) : ∑ a ∈ Gap.box L, ‖field s z u (a+Local.eu k)-field s z u a‖^2 ≤
      6 * Intrinsic.gradient s u := by
    rw [← Intrinsic.units]
    refine sum_le_sum_of_injOn _ hi (subset_univ _) ?_ (fun _ _ _ => Gap.unit_nn _)
    intro a ha
    rw [field_sub s hs hq hR hz u ha (Gap.box_unit hL k)]
    exact single_le_sum (f := fun j => ‖Intrinsic.step s u (f a) (Local.eu j)‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ k)
  rw [G,show gRow (field s z u) = fun a =>
    ‖field s z u (a+Local.eu 0)-field s z u a‖^2 +
    ‖field s z u (a+Local.eu 1)-field s z u a‖^2 from rfl,sum_add_distrib]
  exact (add_le_add (h 0) (h 1)).trans_eq (by ring)

lemma periodic_gradient (hM : 16*L ≤ M) (u : Tor M → Plane) :
    G (Gap.box L) (periodic M u) ≤ gradSq u := by
  have hi : Set.InjOn (offset M) (Gap.box L) := by
    intro a ha b hb h
    have e : (⟨a,ha⟩ : Square L) = ⟨b,hb⟩ := offset_inj hM h
    exact congrArg Subtype.val e
  rw [gradSq,← sum_add_distrib]
  refine sum_le_sum_of_injOn _ hi (subset_univ _) ?_ (fun _ _ _ => by positivity)
  intro a _
  simp only [periodic,gRow,diff,offset_add,le_refl]

def readMap (s : Stars P q y) (z : Flag I) (T : (J → Plane) →L[ℝ] (I → Plane))
    (i : Site) : (J → Plane) →L[ℝ] Plane :=
  let r := Gap.move s i z
  (frame r).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj r.1).comp T)

omit [Fintype I] [Fintype J] in
lemma readMap_eq (s : Stars P q y) (z : Flag I) (T : (J → Plane) →L[ℝ] (I → Plane))
    (i : Site) (x : J → Plane) : readMap s z T i x = field s z (T x) i := by
  rw [field,read_eq]; rfl

def periodicMap (M : ℕ) (i : Site) : (Tor M → Plane) →L[ℝ] Plane :=
  ContinuousLinearMap.proj (offset M i)

def avMap (S : Finset Site) (X : Site → (J → Plane) →L[ℝ] Plane) :=
  (S.card:ℝ)⁻¹ • ∑ i ∈ S, X i

omit [Fintype J] in
lemma avMap_apply (S : Finset Site) (X : Site → (J → Plane) →L[ℝ] Plane) (x : J → Plane) :
    avMap S X x = av S (fun i => X i x) := by
  rw [avMap,smul_apply,_root_.sum_apply]; rfl

lemma avg_diff_bound {S : Finset Site} {d : ℕ} {o : Site} (hd : 1 ≤ d) (hs : S.Nonempty)
    (h : S ⊆ tile o d) (X : Site → Plane) :
    ‖av S X - av (tile o d) X‖^2 ≤ 4*(d:ℝ)^2/S.card * G (tile o d) X := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast card_pos.mpr hs),mul_comm]
  exact (av_bound hs X _).trans ((sq_mono h (fun i => X i-av (tile o d) X)).trans
    (tile_variance X o hd))

def obsConst (c : ℝ) := 128*Real.exp 1^2/c
lemma obsConst_pos (hc : 0 < c) : 0 < obsConst c := by unfold obsConst; positivity

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : (I → Plane) → ℝ} {H : (J → Plane) → ℝ}

lemma gradient_observation {π : Ω → Vec (dim I)}
    (hp : MeasurePreserving π μ (prob (potential F t))) (ht : 0 < t)
    (hf : Continuous F) (hk : ∀ x, 0 ≤ F x) (h : Pinned.Moments (potential F t) a)
    (hc : 0 < c) {g : (I → Plane) → ℝ}
    (hg : ∀ x v, c*g v ≤ F (x+v)+F (x-v)-2*F x)
    (A : (I → Plane) →L[ℝ] Plane) (hD : 0 < D) (ha : ∀ v, ‖A v‖^2 ≤ D*g v) :
    Mean μ (fun x => ‖A (sample π x)‖^2) (obsConst c * D) := by
  refine (sample_bound hp ht hf hk h A (div_pos hD hc) fun x v => (ha v).trans ?_).mono
    (le_of_eq (by unfold obsConst; ring))
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_assoc,mul_comm _ c]
  exact mul_le_mul_of_nonneg_left ((hg _ _).trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)))) hD.le

def both (X : Site → (I → Plane) →L[ℝ] Plane) (Y : Site → (J → Plane) →L[ℝ] Plane)
    (x : Pair I J) (i : Site) := X i (left x) - Y i (right x)

lemma both_meas (X : Site → (I → Plane) →L[ℝ] Plane) (Y : Site → (J → Plane) →L[ℝ] Plane)
    (i : Site) : Measurable (fun x => both X Y x i) := by unfold both left right; fun_prop

lemma both_observation {μ : Measure (Pair I J)}
    (hp : Coupled (prob (potential F t)) (prob (potential H t)) μ) (ht : 0 < t)
    (hf : Continuous F) (hk : ∀ x, 0 ≤ F x) (h : Pinned.Moments (potential F t) a)
    (hf' : Continuous H) (hk' : ∀ x, 0 ≤ H x) (h' : Pinned.Moments (potential H t) b)
    (hc : 0 < c) {X : Site → (I → Plane) →L[ℝ] Plane} {Y : Site → (J → Plane) →L[ℝ] Plane}
    (gx : ∀ x v, c*G (Gap.box L) (fun i => X i v) ≤ F (x+v)+F (x-v)-2*F x)
    (gy : ∀ x v, c*G (Gap.box L) (fun i => Y i v) ≤ H (x+v)+H (x-v)-2*H x)
    (f : (Site → Plane) → Plane)
    (A : (I → Plane) →L[ℝ] Plane) (B : (J → Plane) →L[ℝ] Plane)
    (ha : ∀ x, A x = f (fun i => X i x)) (hb : ∀ y, B y = f (fun i => Y i y))
    (hs : ∀ x y, f (x-y) = f x-f y)
    (hD : 0 < D) (hd : ∀ v, ‖f v‖^2 ≤ D*G (Gap.box L) v) :
    Mean μ (fun x => ‖f (both X Y x)‖^2) (4 * obsConst c * D) := by
  have h₁ : Mean μ (fun x => ‖A (left x)‖^2) (obsConst c*D) :=
    gradient_observation (Couple.fst_mp hp) ht hf hk h hc gx A hD
      (fun v => by rw [ha]; exact hd _)
  have h₂ : Mean μ (fun x => ‖B (right x)‖^2) (obsConst c*D) :=
    gradient_observation (Couple.snd_mp hp) ht hf' hk' h' hc gy B hD
      (fun v => by rw [hb]; exact hd _)
  have he (x) : f (both X Y x) = A (left x)-B (right x) := by
    rw [ha,hb,← hs]; rfl
  simp only [he]
  exact (mean_diff h₁ h₂ (by unfold left; fun_prop) (by unfold right; fun_prop)).mono
    (le_of_eq (by ring))

end LJ.Exp.Atlas.Pressure
