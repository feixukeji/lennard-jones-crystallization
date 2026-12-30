import LJExp.Finite.Exact.Scale
import LJLow.Super

/-!
# Joining displaced lattice pieces

Add the missing absolute interaction, with a fixed coefficient, to the
Hamiltonian. This makes the trial integral supermultiplicative on arbitrary
disjoint lattice sets. Marked sites have a small disc constraint and other
particles keep away from them as they do from missing sites.
-/

open MeasureTheory Set
open scoped ENNReal Classical
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site sites HF bdS dcy)
open Pinned (ee ee_mono)

variable {S U V : Finset Site} {T : Set Site} {κ β ℓ m n a D : ℝ}

def safe (κ ℓ : ℝ) (T : Set Site) (S : Finset Site) : Set (S → Plane) :=
  {v | (∀ i j, ‖v i-v j‖ ≤ 2*κ * ‖triPoint ℓ (i.1-j.1)‖) ∧
    (∀ i, ∀ q : Site, q ∉ S ∨ (q ∈ T ∧ i.1 ≠ q) →
      ‖v i‖ ≤ κ * ‖triPoint ℓ (i.1-q)‖) ∧
    (∀ i, i.1 ∈ T → ‖v i‖ ≤ κ*ℓ)}

lemma safe_measurable (κ ℓ : ℝ) (T : Set Site) (S : Finset Site) :
    MeasurableSet (safe κ ℓ T S) := by
  simp only [safe,ofPred_and,ofPred_forall]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    measurableSet_le ((measurable_pi_apply i).sub (measurable_pi_apply j)).norm measurable_const).inter
    ((MeasurableSet.iInter fun i => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply i).norm measurable_const).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply i).norm measurable_const))

def cost (m n ℓ a D : ℝ) (S : Finset Site) (v : S → Plane) :=
  HF m n (sites ℓ S + v) + D * bdS n a S - S.card * Gen.latEnergy m n ℓ

def trial (m n κ β ℓ a D : ℝ) (T : Set Site) (S : Finset Site) :=
  ∫⁻ v in safe κ ℓ T S, ee (-β * cost m n ℓ a D S v)

def cross (n a : ℝ) (U V : Finset Site) :=
  ∑ i : U, ∑ j : V, dcy n (triPoint a i.1 - triPoint a j.1)

lemma cross_nonneg (n a : ℝ) (U V : Finset Site) : 0 ≤ cross n a U V :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Low.dcy_pos _ _).le

lemma cross_symm (n a : ℝ) (U V : Finset Site) : cross n a U V = cross n a V U := by
  unfold cross; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Low.dcy_sub_comm _ _ _

def left (h : S = U ∪ V) (i : U) : S :=
  ⟨i.1, by rw [h]; exact Finset.mem_union_left _ i.2⟩

def right (h : S = U ∪ V) (i : V) : S :=
  ⟨i.1, by rw [h]; exact Finset.mem_union_right _ i.2⟩

private def combine (h : S = U ∪ V) (hd : Disjoint U V) : (U ⊕ V) ≃ S :=
  Equiv.ofBijective (Sum.elim (left h) (right h)) (by
    refine ⟨Function.Injective.sumElim (fun i j e => Subtype.ext (congrArg (fun p : S => p.val) e))
      (fun i j e => Subtype.ext (congrArg (fun p : S => p.val) e)) (fun i j e => ?_),?_⟩
    · have he : i.1 = j.1 := congrArg Subtype.val e
      exact Finset.disjoint_left.mp hd i.2 (he.symm ▸ j.2)
    · rintro ⟨i,hi⟩
      rw [h,Finset.mem_union] at hi
      exact hi.elim (fun hp => ⟨.inl ⟨_,hp⟩,rfl⟩) (fun hp => ⟨.inr ⟨_,hp⟩,rfl⟩))

lemma sum_union (h : S = U ∪ V) (hd : Disjoint U V) (f : S → ℝ) :
    ∑ i, f i = ∑ i, f (left h i) + ∑ i, f (right h i) := by
  rw [← (combine h hd).sum_comp f,Fintype.sum_sum_type]; rfl

lemma bdS_split (hn : 2 < n) (ha : 0 < a) (h : S = U ∪ V) (hd : Disjoint U V) :
    bdS n a U + bdS n a V = bdS n a S + 2 * cross n a U V := by
  let f := fun i j : Site => dcy n (triPoint a i - triPoint a j)
  have eq (W : Finset Site) : bdS n a W = (∑ i : W, ∑' j, f i.1 j) - ∑ i : W, ∑ j : W, f i.1 j.1 := by
    rw [bdS,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Low.tsum_notMem (Low.summable_dcy ha hn _) W
  have he : (∑ i : S, ∑ j : S, f i.1 j.1) =
      (∑ i : U, ∑ j : U, f i.1 j.1) + cross n a U V +
      (cross n a V U + ∑ i : V, ∑ j : V, f i.1 j.1) := by
    rw [sum_union h hd]
    simp only [sum_union h hd,Finset.sum_add_distrib]
    rfl
  rw [eq,eq,eq,he,cross_symm n a V,sum_union h hd]
  simp only [left,right]
  ring

lemma cross_bound (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ D : ℝ, 0 < D ∧ ∀ p q : Site, p ≠ q → ∀ x : Plane, ‖triPoint a (p-q)‖ ≤ ‖x‖ →
      Gen.V m n ‖x‖ ≤ D * dcy n (triPoint a p - triPoint a q) := by
  obtain ⟨C,hC,h⟩ := Low.SPair.abs_V_le hn hm ha
  refine ⟨C+1,by positivity,fun p q hp x hx => ?_⟩
  rw [← Low.triPoint_sub']
  exact ((le_abs_self _).trans (h x ((Low.norm_triPoint_pos ha (sub_ne_zero.mpr hp)).trans hx))).trans
    (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_nonpos (by positivity)
      (add_le_add le_rfl hx) (by linarith)) (Low.dcy_pos _ _).le (by positivity))

lemma safe_distance (hl : 0 < ℓ) (hκ : κ ≤ 1/100) (ha : 0 < a) (hal : 2*a ≤ ℓ)
    {x : S → Plane} (hx : x ∈ safe κ ℓ T S) (i j : S) :
    ‖triPoint a (i.1-j.1)‖ ≤ ‖(sites ℓ S + x) i - (sites ℓ S + x) j‖ := by
  have h₁ := (hx.1 i j).trans (mul_le_mul_of_nonneg_right
    (show 2*κ ≤ 1/2 by linarith) (norm_nonneg _))
  have h₂ : 2 * ‖triPoint a (i.1-j.1)‖ ≤ ‖triPoint ℓ (i.1-j.1)‖ := by
    rw [Gen.triPoint_one_norm _ ha,Gen.triPoint_one_norm _ hl,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hal (norm_nonneg _)
  have h₃ := norm_sub_le ((sites ℓ S + x) i - (sites ℓ S + x) j) (x i-x j)
  rw [show (sites ℓ S + x) i - (sites ℓ S + x) j - (x i-x j) = triPoint ℓ (i.1-j.1)
    by rw [Low.triPoint_sub']; simp only [Pi.add_apply,sites]; abel] at h₃
  linarith

private lemma safe_join (h : S = U ∪ V) (hd : Disjoint U V) (x : S → Plane)
    (hu : x ∘ left h ∈ safe κ ℓ T U) (hv : x ∘ right h ∈ safe κ ℓ T V) :
    x ∈ safe κ ℓ T S := by
  have h₁ (i : U) (j : V) : ‖x (left h i) - x (right h j)‖ ≤ 2*κ * ‖triPoint ℓ (i.1-j.1)‖ := by
    have h₂ : ‖x (left h i)‖ ≤ κ * ‖triPoint ℓ (i.1-j.1)‖ :=
      hu.2.1 i _ (Or.inl (fun hj => Finset.disjoint_left.mp hd hj j.2))
    have h₃ : ‖x (right h j)‖ ≤ κ * ‖triPoint ℓ (j.1-i.1)‖ :=
      hv.2.1 j _ (Or.inl (Finset.disjoint_left.mp hd i.2))
    rw [← neg_sub i.1, Local.triPoint_neg, norm_neg] at h₃
    exact (norm_sub_le _ _).trans (by linarith)
  refine ⟨?_,?_,?_⟩
  · intro i j
    obtain ⟨i|i,rfl⟩ := (combine h hd).surjective i
    all_goals obtain ⟨j|j,rfl⟩ := (combine h hd).surjective j
    · exact hu.1 i j
    · exact h₁ i j
    · change ‖x (right h i) - x (left h j)‖ ≤ 2*κ * ‖triPoint ℓ (i.1-j.1)‖
      rw [norm_sub_rev,← neg_sub j.1,Local.triPoint_neg,norm_neg]; exact h₁ j i
    · exact hv.1 i j
  · intro i q hq
    obtain ⟨i|i,rfl⟩ := (combine h hd).surjective i
    · exact hu.2.1 i q (hq.imp_left fun hn hq' => hn (by rw [h]; exact Finset.mem_union_left _ hq'))
    · exact hv.2.1 i q (hq.imp_left fun hn hq' => hn (by rw [h]; exact Finset.mem_union_right _ hq'))
  · intro i
    obtain ⟨i|i,rfl⟩ := (combine h hd).surjective i
    · exact hu.2.2 i
    · exact hv.2.2 i

private lemma cost_join (hn : 2 < n) (ha : 0 < a) (hal : 2*a ≤ ℓ)
    (hκ : κ ≤ 1/100) (hD : 0 < D)
    (hb : ∀ p q : Site, p ≠ q → ∀ x : Plane, ‖triPoint a (p-q)‖ ≤ ‖x‖ →
      Gen.V m n ‖x‖ ≤ D * dcy n (triPoint a p - triPoint a q))
    (h : S = U ∪ V) (hd : Disjoint U V) (x : S → Plane) (hx : x ∈ safe κ ℓ T S) :
    cost m n ℓ a D S x ≤ cost m n ℓ a D U (x ∘ left h) + cost m n ℓ a D V (x ∘ right h) := by
  let f := fun i j : S => Gen.V m n ‖(sites ℓ S + x) i - (sites ℓ S + x) j‖
  have h₁ : (∑ i : U, ∑ j : V, f (left h i) (right h j)) ≤ D * cross n a U V := by
    simp only [cross,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb _ _ ?_ _
      (safe_distance (by linarith) hκ ha hal hx (left h i) (right h j))
    exact fun he => Finset.disjoint_left.mp hd i.2 (he.symm ▸ j.2)
  have h₂ : (∑ j : V, ∑ i : U, f (right h j) (left h i)) =
      ∑ i : U, ∑ j : V, f (left h i) (right h j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold f; rw [norm_sub_rev]
  have he : HF m n (sites ℓ S + x) =
      HF m n (sites ℓ U + x ∘ left h) + HF m n (sites ℓ V + x ∘ right h) +
      ∑ i : U, ∑ j : V, f (left h i) (right h j) := by
    change 1/2 * (∑ i, ∑ j, f i j) = 1/2 * (∑ i, ∑ j, f (left h i) (left h j)) +
      1/2 * (∑ i, ∑ j, f (right h i) (right h j)) + _
    simp only [sum_union h hd,Finset.sum_add_distrib,h₂]
    ring
  have hc : (S.card:ℝ) = U.card + (V.card:ℝ) := by rw [h,Finset.card_union_of_disjoint hd,Nat.cast_add]
  unfold cost
  rw [he,hc]
  linarith only [h₁,congrArg (D * ·) (bdS_split hn ha h hd),mul_nonneg hD.le (cross_nonneg n a U V)]

theorem trial_join (hn : 2 < n) (ha : 0 < a) (hal : 2*a ≤ ℓ)
    (hκ : κ ≤ 1/100) (hβ : 0 < β) (hD : 0 < D)
    (hb : ∀ p q : Site, p ≠ q → ∀ x : Plane, ‖triPoint a (p-q)‖ ≤ ‖x‖ →
      Gen.V m n ‖x‖ ≤ D * dcy n (triPoint a p - triPoint a q))
    (T : Set Site) (h : S = U ∪ V) (hd : Disjoint U V) :
    trial m n κ β ℓ a D T U * trial m n κ β ℓ a D T V ≤ trial m n κ β ℓ a D T S := by
  let G (W : Finset Site) := (safe κ ℓ T W).indicator fun v => ee (-β * cost m n ℓ a D W v)
  have he (W : Finset Site) : trial m n κ β ℓ a D T W = ∫⁻ v, G W v :=
    (lintegral_indicator (safe_measurable κ ℓ T W) _).symm
  let e := combine h hd
  let r := (MeasurableEquiv.piCongrLeft (fun _ : S => Plane) e).symm
  let s := MeasurableEquiv.sumPiEquivProdPi (fun _ : U ⊕ V => Plane)
  have hr : MeasurePreserving r volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : S => Plane) e).symm _
  have hs : MeasurePreserving s volume (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact volume_measurePreserving_sumPiEquivProdPi _
  rw [he,he,he]
  refine (Low.lintegral_mul_le_prod (G U) (G V)).trans ?_
  rw [hs.lintegral_map_equiv,hr.lintegral_map_equiv]
  refine lintegral_mono fun x => ?_
  have er (i) : r x i = x (e i) := by
    obtain ⟨y,rfl⟩ := r.symm.surjective x
    rw [r.apply_symm_apply]
    exact (Equiv.piCongrLeft_apply_apply (P := fun _ : S => Plane) e y i).symm
  have eu : (s (r x)).1 = x ∘ left h := funext fun i => er (.inl i)
  have ev : (s (r x)).2 = x ∘ right h := funext fun i => er (.inr i)
  rw [eu,ev]
  unfold G
  by_cases hu : x ∘ left h ∈ safe κ ℓ T U
  · by_cases hv : x ∘ right h ∈ safe κ ℓ T V
    · have hx := safe_join h hd x hu hv
      rw [indicator_of_mem hu,indicator_of_mem hv,indicator_of_mem hx,ee,ee,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,← mul_add]
      exact ee_mono (mul_le_mul_of_nonpos_left (cost_join hn ha hal hκ hD hb h hd x hx) (by linarith))
    rw [indicator_of_notMem hv,mul_zero]; exact zero_le
  rw [indicator_of_notMem hu,zero_mul]; exact zero_le

end LJ.Exp.Finite.Exact
