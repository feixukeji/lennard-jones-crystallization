import LJExp.Atlas.Pressure.Sites

/-! # A single matched free coordinate, including a site adjacent to a pin -/

open Finset MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation LJ.Exp.Euclidean
open Labels (Stars Flag)

variable {I J : Type} [Fintype I] [Fintype J] {K : I → Prop} {y : I → Plane}
  {q R t a b m n κ β ℓ B C D r : ℝ} {M : ℕ} [NeZero M] {χ : ℝ → ℝ}
  {μ : Measure (Pair J (Tor M))}

def single (i : I) : Chart Unit I :=
  ⟨⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩,fun _ => LinearIsometryEquiv.refl ℝ _⟩

omit [Fintype I] in
lemma single_put (i : I) (v : Unit → Plane) : (single i).put v i = v () :=
  (single i).put_at v ()

omit [Fintype I] in
lemma single_out (i : I) (v : Unit → Plane) (j : I) (h : (single i).put v j ≠ 0) : i = j := by
  by_contra e
  exact h ((single i).put_out _ (fun ⟨_,he⟩ => e he))

lemma all_loss (hn : 2 < n) : ∃ D : ℝ, 0 < D ∧ ∀ M, loss n (cut M) ≤ D := by
  obtain ⟨σ,D,_,hd,h⟩ := loss_tail hn
  have he : cut 1 = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
    rw [mem_cut,Nat.cast_one] at hv; linarith [rad_one v]
  exact ⟨D,hd,fun M => by simpa [he] using h M 1 le_rfl⟩

set_option maxHeartbeats 700000 in
lemma single_drive (s : Stars (Gap.far K y R) q y) (e : J ↪ I)
    (T : (J → Plane) →L[ℝ] (I → Plane))
    (he : ∀ i, K i ↔ i ∉ Set.range e) (hT : ∀ x j, T x (e j) = x j)
    (ht : ∀ x, Labels.Locked K (T x)) (i : J)
    (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8) (hb : 0 < β) (hl : 0 < ℓ)
    (hB : 0 < B)
    (hw : ∀ v, ∀ x d, |work m n χ κ β ℓ v x d| ≤ B*Vibration.wt n v*‖x‖*‖d‖)
    (h₁ : ∀ v ∈ cut M, ∀ j, Mean μ (fun x => ‖Intrinsic.step s (T (left x)) j v.1‖^2)
      (C*scale v))
    (h₂ : ∀ v ∈ cut M, ∀ j, Mean μ (fun x => ‖diff (right x) v.1 j‖^2) (C*scale v))
    (hr : 0 < r) :
    ∃ H, Mean μ H (2*B*C*loss n (cut M)/r) ∧ ∀ x v,
      -drive (single i) (single 0) (model m n χ κ β ℓ M s T) (Kper m n χ κ β ℓ M) x v ≤
      H x + 2*B*loss n (cut M)*r * ‖v ()‖^2 := by
  let f := fun k : Fin 6 => (e i,k)
  let g := fun _ : Unit => (0 : Tor M)
  obtain ⟨Y,hY,hg⟩ := long_bound f (fun _ _ h => congrArg Prod.snd h)
    (fun v => Gap.move s v.1) (cut M) (fun x v a => Intrinsic.step s (T (left x)) a v.1)
    hB hw h₁ hr
  obtain ⟨Z,hZ,htor⟩ := long_bound g (fun _ _ _ => Subsingleton.elim _ _)
    (fun v => Equiv.addRight (offset M v.1)) (cut M) (fun x v a => diff (right x) v.1 a)
    hB hw h₂ hr
  refine ⟨_,((hY.mul (by norm_num : (0:ℝ) ≤ 1/12)).add
    (hZ.mul (by norm_num : (0:ℝ) ≤ 1/2))).mono ?_,?_⟩
  · simp only [Fintype.card_fin,Fintype.card_unit,Nat.cast_ofNat,Nat.cast_one]; exact le_of_eq (by ring)
  intro x v
  let U := T ((single i).put v)
  let V := (single (0 : Tor M)).put v
  have hu (j) (hj : Intrinsic.read U j ≠ 0) : j ∈ Set.range f := by
    have h : U j.1 ≠ 0 := fun h => hj (Intrinsic.read_zero h)
    have h' : j.1 ∈ Set.range e := by_contra fun hh => h (ht _ _ ((he _).mpr hh))
    obtain ⟨l,hl⟩ := h'
    have hh : (single i).put v l ≠ 0 := by rwa [← hT ((single i).put v) l,hl]
    exact ⟨j.2,Prod.ext ((congrArg e (single_out _ _ _ hh)).trans hl) rfl⟩
  have hv (j) (hj : V j ≠ 0) : j ∈ Set.range g := ⟨(),single_out _ _ _ hj⟩
  have h₃ := (abs_le.mp (hg x (Intrinsic.read U) hu)).1
  have h₄ := (abs_le.mp (htor x V hv)).2
  have h₅ (k) : ‖Intrinsic.read U (f k)‖ = ‖v ()‖ := by
    rw [norm_read]; change ‖T _ (e i)‖ = _; rw [hT,single_put]
  have h₆ : V (g ()) = v () := single_put _ _
  simp only [h₅,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h₃
  rw [Fintype.sum_unique,show default = () from rfl,h₆] at h₄
  change -(Y x + 2*B*loss n (cut M)*r*(6*‖v ()‖^2)) ≤
    ∑ w ∈ cut M, ∑ a, work m n χ κ β ℓ w (Intrinsic.step s (T (left x)) a w.1)
      (Intrinsic.step s U a w.1) at h₃
  change (∑ w ∈ cut M, ∑ a, work m n χ κ β ℓ w (diff (right x) w.1 a) (diff V w.1 a)) ≤
    Z x + 2*B*loss n (cut M)*r*‖v ()‖^2 at h₄
  simp only [drive,sub_apply,ContinuousLinearMap.comp_apply,graph_deriv m n hχ hk hk' hb hl,
    tor_deriv m n hχ hk hk' hb hl,graphWork,torWork]
  rw [sum_comm (s := univ) (t := cut M)]
  unfold U at h₃
  unfold V at h₄
  linarith only [h₃,h₄]

variable {F : (J → Plane) → ℝ} {H : (Tor M → Plane) → ℝ}

lemma single_diff (i : J) (ht : 0 < t) (hd : 0 < D) (hl : loss n (cut M) ≤ D)
    (hb : 0 < B) (hc : 0 < C)
    (hs : ∀ p b, ZeroMean μ (score (single i) (single 0) F H t p b))
    (h : ∀ r : ℝ, 0 < r →
      ∃ Y, Mean μ Y (2*B*C*loss n (cut M)/r) ∧ ∀ x v,
        -drive (single i) (single 0) F H x v ≤ Y x + 2*B*loss n (cut M)*r * ‖v ()‖^2) :
    Mean μ (fun x => ‖left x i-right x 0‖^2) (4*B^2*C*D^2/t^2) := by
  let r := t/(2*B*D)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨Y,hY,h⟩ := h r hr
  have h₁ : 2*B*loss n (cut M)*r ≤ t :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity)) hr.le).trans_eq
      (by unfold r; field_simp)
  have h₂ : Mean μ (score (single i) (single 0) F H t (fun _ => 1) 0) 0 :=
    ⟨(hs _ _).1,(hs _ _).2.le⟩
  refine (mean_scale (mean_le (hY.add h₂) (by unfold left right; fun_prop)
    (fun _ => mul_nonneg ht.le (sq_nonneg _)) ?_) ht).mono ?_
  swap
  · rw [add_zero]
    refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl (by positivity)) hr.le) ht.le).trans_eq ?_
    unfold r; field_simp; norm_num
  intro x
  let v := delta (single i) (single 0) x
  have he : probe (fun _ => 1) 0 v = v := by funext j; simp [probe]
  change t*‖v ()‖^2 ≤ Y x + (drive (single i) (single 0) F H x (probe (fun _ => 1) 0 v) +
    2*t*∑ j, ⟪probe (fun _ => 1) 0 v j,v j⟫)
  rw [he,Fintype.sum_unique,real_inner_self_eq_norm_sq]
  change _ ≤ Y x + (drive (single i) (single 0) F H x v + 2*t*‖v ()‖^2)
  linarith only [h x v,mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖v ()‖)]

end LJ.Exp.Atlas.Pressure
