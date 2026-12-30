import LJExp.Atlas.Row
import LJExp.Euclidean.Transfer

/-! # Differentiating the two energies on a common space -/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Gap Vibration
open Labels (Flag Stars)
open LJ.Exp.Euclidean (Vec dim pack)

variable {I J : Type} [Fintype I] [Fintype J] {P K : I → Prop} {q ℓ m n κ β : ℝ}
  {χ : ℝ → ℝ} {y : I → Plane} (s : Stars P q y)

def place : (I → Plane) →L[ℝ] (I → Plane) :=
  ContinuousLinearMap.pi fun i => (siteFrame s i).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj i)

def view (z : Flag I) : (I → Plane) →L[ℝ] Plane :=
  ((flagFrame s z).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((ContinuousLinearMap.proj z.1).comp (place s))

omit [Fintype I] in
lemma view_eq (z : Flag I) (u : I → Plane) : view s z u = Intrinsic.read u z := by
  change (flagFrame s z).symm (siteFrame s z.1 (u z.1)) = _
  rw [← flag_read,LinearIsometryEquiv.symm_apply_apply]

def differenceMap (z : Flag I) (v : Low.Site) := view s (move s v z) - view s z

omit [Fintype I] in
lemma differenceMap_apply (z : Flag I) (v : Low.Site) (u : I → Plane) :
    differenceMap s z v u = Intrinsic.step s u z v := by
  rw [differenceMap,sub_apply,view_eq,view_eq]; rfl

abbrev Edge (I : Type) := Flag I × NZ

def edges (I : Type) [Fintype I] (M : ℕ) : Finset (Edge I) := univ ×ˢ cut M

def obs (T : Vec (dim J) →L[ℝ] (I → Plane)) (i : Edge I) :=
  (differenceMap s i.1 i.2.1).comp T

def changeMap (K : I → Prop) (T : Vec (dim J) →L[ℝ] (I → Plane)) (i : Edge I) :=
  if valid K y i.1.1 i.2 then
    (twist s i.1 i.2).comp ((view s (move s i.2.1 i.1)).comp T) else -obs s T i

omit [Fintype I] in
lemma obs_apply (T : Vec (dim J) →L[ℝ] (I → Plane)) (i : Edge I) (x : Vec (dim J)) :
    obs s T i x = Intrinsic.step s (T x) i.1 i.2.1 := differenceMap_apply ..

omit [Fintype I] in
lemma changeMap_apply (K : I → Prop) (T : Vec (dim J) →L[ℝ] (I → Plane)) (i : Edge I)
    (x : Vec (dim J)) : changeMap s K T i x = residual s K i.1 i.2 (T x) := by
  rw [changeMap,residual]
  split
  · rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,view_eq]
  rw [neg_apply,obs_apply]

def responseSum (K : I → Prop) (T : Vec (dim J) →L[ℝ] (I → Plane)) (M : ℕ)
    (F : Plane → Plane → ℝ) (ℓ : ℝ) :=
  stressMap (edges I M) (fun i => F (triPoint ℓ i.2.1)) (obs s T) (changeMap s K T)

lemma responseSum_apply (K : I → Prop) (T : Vec (dim J) →L[ℝ] (I → Plane)) (M : ℕ)
    (F : Plane → Plane → ℝ) (ℓ : ℝ) (x w : Vec (dim J)) :
    responseSum s K T M F ℓ x w = ∑ z, ∑ v ∈ cut M,
      fderiv ℝ (F (triPoint ℓ v.1)) (Intrinsic.step s (T x) z v.1) (residual s K z v (T w)) := by
  simp only [responseSum,stressMap,edges,_root_.sum_apply,sum_product,
    ContinuousLinearMap.comp_apply,obs_apply,changeMap_apply]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def tangent (f : V → ℝ) (x w : V) := f x + fderiv ℝ f x w

lemma tangent_sum {S : Type} {t : Finset S} {f : S → V → ℝ} {x : V}
    (h : ∀ i ∈ t, DifferentiableAt ℝ (f i) x) (w : V) :
    tangent (fun y => ∑ i ∈ t, f i y) x w = ∑ i ∈ t, tangent (f i) x w := by
  simp only [tangent,fderiv_fun_sum h,_root_.sum_apply,sum_add_distrib]

lemma tangent_const {f : V → ℝ} {x : V} (h : DifferentiableAt ℝ f x) (r : ℝ) (w : V) :
    tangent (fun y => r*f y) x w = r*tangent f x w := by
  rw [tangent,tangent,fderiv_const_mul h,smul_apply,smul_eq_mul,mul_add]

lemma tangent_comp {f : Plane → ℝ} (h : Differentiable ℝ f) (T : V →L[ℝ] Plane) (x w : V) :
    tangent (fun y => f (T y)) x w = jet f (T x) (T w) := by
  change tangent (f ∘ T) x w = _
  rw [tangent,jet,fderiv_comp _ (h _) T.differentiableAt,T.fderiv]
  rfl

def pulled (T : (J → Plane) →L[ℝ] (I → Plane)) :=
  T.comp (pack J).symm.toContinuousLinearMap

lemma model_tangent (m n : ℝ) (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8) (hb : 0 < β)
    (hl : 0 < ℓ) (M : ℕ) (T : (J → Plane) →L[ℝ] (I → Plane)) (x w : Vec (dim J)) :
    tangent (Euclidean.lift (model m n χ κ β ℓ M s T)) x w =
    1/12 * ∑ z, ∑ v ∈ cut M, jet (Wz m n χ κ β (triPoint ℓ v.1))
      (Intrinsic.step s (pulled T x) z v.1) (Intrinsic.step s (pulled T w) z v.1) := by
  let f := fun v : NZ => Wz m n χ κ β (triPoint ℓ v.1)
  let d := fun z v => obs s (pulled T) (z,v)
  let g := fun z v u => f v (d z v u)
  have hd (v : NZ) := (Euclidean.smooth_bond m n hχ hk hk' hb
    (Low.triPoint_ne_zero hl v.2)).differentiable (by norm_num)
  have h (z) (v) (_ : v ∈ cut M) : DifferentiableAt ℝ (g z v) x :=
    (hd v _).comp x (d z v).differentiableAt
  have eq : Euclidean.lift (model m n χ κ β ℓ M s T) =
      fun u => 1/12 * ∑ z, ∑ v ∈ cut M, g z v u := by
    funext u; simp only [g,d,obs_apply]; rfl
  rw [eq,tangent_const (DifferentiableAt.fun_sum (fun z _ => DifferentiableAt.fun_sum (h z))),
    tangent_sum (fun z _ => DifferentiableAt.fun_sum (h z))]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [tangent_sum (h z)]
  exact sum_congr rfl fun v _ => (tangent_comp (hd v) (d z v) x w).trans (by
    simp only [d,obs_apply])

variable {N : ℕ} {Y : Fin N → Plane}

def actual (m n : ℝ) (χ : ℝ → ℝ) (κ β : ℝ) (Y : Fin N → Plane) {y : Fin N → Plane}
    {P : Fin N → Prop} (s : Stars P q y) (T : (J → Plane) →L[ℝ] (Fin N → Plane))
    (x : J → Plane) := Comparison.vibrationEnergy m n χ κ β Y (physical s (T x))

lemma actual_tangent {P : Fin N → Prop} {y : Fin N → Plane} (s : Stars P q y)
    (m n : ℝ) (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8) (hb : 0 < β)
    (hy : Function.Injective Y) (T : (J → Plane) →L[ℝ] (Fin N → Plane)) (x w : Vec (dim J)) :
    tangent (Euclidean.lift (actual m n χ κ β Y s T)) x w =
    1/2 * ∑ i, ∑ j ∈ univ.erase i, entry Y (Wz m n χ κ β)
      (physical s (pulled T x)) (physical s (pulled T w)) i j := by
  let f := fun i j => Wz m n χ κ β (Y j-Y i)
  let R := (place s).comp (pulled T)
  let π : Fin N → ((Fin N → Plane) →L[ℝ] Plane) := fun i => ContinuousLinearMap.proj i
  let d := fun i j : Fin N => (π j - π i).comp R
  let g := fun i j u => f i j (d i j u)
  have hd (i j) (hj : j ∈ univ.erase i) : Differentiable ℝ (f i j) :=
    (Euclidean.smooth_bond m n hχ hk hk' hb
      (sub_ne_zero.mpr (hy.ne (mem_erase.mp hj).1))).differentiable (by norm_num)
  have h (i j) (hj : j ∈ univ.erase i) : DifferentiableAt ℝ (g i j) x :=
    (hd i j hj _).comp x (d i j).differentiableAt
  have eq : Euclidean.lift (actual m n χ κ β Y s T) =
      fun u => 1/2 * ∑ i, ∑ j ∈ univ.erase i, g i j u := by
    funext u; rw [Euclidean.lift,Function.comp_apply,actual,Pinned.energy_pairs]; rfl
  rw [eq,tangent_const (DifferentiableAt.fun_sum (fun i _ => DifferentiableAt.fun_sum (h i))),
    tangent_sum (fun i _ => DifferentiableAt.fun_sum (h i))]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [tangent_sum (h i)]
  exact sum_congr rfl fun j hj => tangent_comp (hd i j hj) (d i j) x w

end LJ.Exp.Atlas
