import LJExp.Atlas.Replacement.Reflect

/-! # A test metric on the reflected torus

We keep one point value divided by the logarithm. Its cost is bounded
in expectation, and all evaluations have a logarithmic dual bound.
-/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Replacement
open LJ Deformation Vibration
open LJ.Low (Site)
open LJ.Exp.Euclidean (Vec dim pack)

variable {N M L : ℕ} [NeZero N] [NeZero M]

def metric (M : ℕ) (i : Tor N) (u : Tor N → Plane) :=
  gradSq u + (Pinned.H M)⁻¹*‖u i‖^2

lemma point_metric (hn : N ≤ M) (i : Tor N) (u : Tor N → Plane) (j : Tor N) :
    ‖u j‖^2 ≤ 32*Pinned.H M * metric M i u := by
  have h := zero_lt_one.trans_le (Pinned.H_one M)
  have ha : Pinned.H N ≤ Pinned.H M := by
    have hn' : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos _
    exact add_le_add le_rfl (Real.log_le_log hn' (by exact_mod_cast hn))
  have e := (Pinned.point_diff u j i).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 16)) (gradSq_nonneg u))
  have d := norm_sq_sum_le (u j-u i) (u i)
  rw [sub_add_cancel] at d
  rw [metric,mul_add,mul_assoc 32 (Pinned.H M) ((Pinned.H M)⁻¹*_),
    mul_inv_cancel_left₀ h.ne']
  linarith only [d,e,sq_nonneg ‖u i‖]

def ev (j : Tor N) : (Tor N → Plane) →L[ℝ] Plane := ContinuousLinearMap.proj j

theorem metric_basis (hn : N ≤ M) (i : Tor N) :
    ∃ (d : ℕ) (E : (Tor N → Plane) ≃ₗ[ℝ] Vec d), ∀ u, ‖E u‖^2 = metric M i u := by
  let A := Tor N ⊕ Tor N ⊕ Unit
  let g : A → ((Tor N → Plane) →L[ℝ] Plane) := Sum.elim
    (fun j => ev (j+offset N (1,0))-ev j)
    (Sum.elim (fun j => ev (j+offset N (0,1))-ev j) (fun _ => √((Pinned.H M)⁻¹) • ev i))
  have h : 0 < Pinned.H M := zero_lt_one.trans_le (Pinned.H_one M)
  have eq (u) : ∑ a, ‖g a u‖^2 = metric M i u := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [g,Sum.elim_inl,Sum.elim_inr,sub_apply,smul_apply,Fintype.sum_unique,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity : 0 ≤ (Pinned.H M)⁻¹),
      ← add_assoc]
    rfl
  have hin (u) (hu : ∀ a, g a u = 0) : u = 0 := by
    funext j
    have hj := point_metric hn i u j
    rw [← eq] at hj
    simp only [hu,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      sum_const_zero,mul_zero] at hj
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (u j)])
  obtain ⟨d,E,hE⟩ := Euclidean.basis_for g hin
  exact ⟨d,E,fun u => (hE u).trans (eq u)⟩

def torDiff (M : ℕ) [NeZero M] (i : Site × NZ) : Vec (dim (Tor M)) →L[ℝ] Plane :=
  (ev (offset M i.1 + offset M i.2.1) - ev (offset M i.1)).comp
    (pack (Tor M)).symm.toContinuousLinearMap

def inside (M L : ℕ) (S : Finset (Site × NZ)) :=
  ∀ i ∈ S, i.1 ∈ Gap.box L ∧ i.1+i.2.1 ∈ Gap.box L ∧ i.2 ∈ cut M

variable {n c t : ℝ} {S : Finset (Site × NZ)}

lemma tor_increments (hn : 2 < n) (hM : 16*L ≤ M) (hS : inside M L S)
    (u : Vec (dim (Tor M))) :
    ∑ i ∈ S, Vibration.wt n i.2*‖torDiff M i u‖^2 ≤
      weightSum n * gradSq ((pack (Tor M)).symm u) := by
  have h := Vibration.weighted_le hn (cut M) ((pack (Tor M)).symm u)
  rw [← sum_product'] at h
  refine le_trans (sum_le_sum_of_injOn (fun i => (i.2,offset M i.1)) ?_ ?_
    (fun _ _ => le_rfl) (fun i _ _ => mul_nonneg (wt_pos _ _).le (sq_nonneg _))) h
  · intro i hi j hj e
    have hu : (⟨i.1,(hS i hi).1⟩ : Pressure.Square L) = ⟨j.1,(hS j hj).1⟩ :=
      Pressure.offset_inj hM (congrArg Prod.snd e)
    exact Prod.ext (congrArg Subtype.val hu) (congrArg Prod.fst e)
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact mem_product.mpr ⟨(hS i hi).2.2,mem_univ _⟩

lemma grad_scale (u : Tor M → Plane) (r : ℝ) : gradSq (r • u) = r^2*gradSq u := by
  simp only [gradSq,diff,Pi.smul_apply,← smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    ← mul_sum,mul_add]

lemma tor_metric (hn : 2 < n) (hM : 16*L ≤ M) (hS : inside M L S)
    {F : (Tor M → Plane) → ℝ} (ht : 0 < t) (hc : 0 < c)
    (hk : Euclidean.SmoothEnergy (Euclidean.lift (Euclidean.potential F t)))
    (hg : ∀ x v, c*gradSq v ≤ F (x+v)+F (x-v)-2*F x)
    (x v : Vec (dim (Tor M))) :
    ∑ i ∈ S, Vibration.wt n i.2*‖torDiff M i v‖^2 ≤
      weightSum n/c * Euclidean.Couple.Hess (Euclidean.lift (Euclidean.potential F t)) x v := by
  have h : c*gradSq ((pack (Tor M)).symm v) ≤
      Euclidean.Couple.Hess (Euclidean.lift (Euclidean.potential F t)) x v := by
    refine Euclidean.potential_hess hk ht (fun y r => ?_) x
    simp only [Euclidean.lift,Function.comp_apply,map_add,map_sub,map_smul]
    exact le_trans (le_of_eq (by rw [grad_scale]; ring))
      (hg ((pack (Tor M)).symm y) (r • (pack (Tor M)).symm v))
  exact (tor_increments hn hM hS v).trans (le_trans (le_of_eq (by field_simp))
    (mul_le_mul_of_nonneg_left h (div_nonneg (weightSum_nonneg _) hc.le)))

end LJ.Exp.Atlas.Replacement
