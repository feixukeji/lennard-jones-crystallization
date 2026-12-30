import LJExp.Finite.Exact.Glue
import LJExp.Finite.Pairs
import Mathlib.MeasureTheory.Integral.Average

/-! # Total missing interaction of a partition, including marked cells -/

open Filter Set MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site dcy bdS)

variable {S U V : Finset Site} {u n a : ℝ}

lemma edges_le (hn : 2 < n) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset Site, edges S ≤ C * bdS n a S := by
  let f := fun p => dcy n (triPoint a p)
  have hp (p) := Low.dcy_pos n (triPoint a p)
  refine ⟨(f (1,0))⁻¹+(f (0,1))⁻¹,add_pos (inv_pos.mpr (hp _)) (inv_pos.mpr (hp _)),fun S => ?_⟩
  have h (p : Site) : (Gen.exits S p:ℝ) ≤ (f p)⁻¹ * bdS n a S := by
    rw [le_inv_mul_iff₀ (hp p),mul_comm,bdS_sum hn ha]
    have hs : Summable (fun v => (Gen.exits S v:ℝ) * dcy n (triPoint a v)) :=
      Summable.of_nonneg_of_le (fun i => mul_nonneg (Nat.cast_nonneg _) (hp _).le)
        (fun i => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Gen.exits_le_card _ _)) (hp _).le)
        ((Low.summable_dcy_zero ha hn).mul_left (S.card:ℝ))
    exact hs.le_tsum p fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hp _).le
  rw [add_mul]
  exact add_le_add (h _) (h _)

def separated {I : Type} [DecidableEq I] (f : Site → I) (n a : ℝ) (S : Finset Site) :=
  ∑ i : S, ∑ j : S, if f i.1 = f j.1 then 0 else dcy n (triPoint a i.1 - triPoint a j.1)

lemma separated_split {I : Type} [DecidableEq I] (f : Site → I)
    (hn : 2 < n) (ha : 0 < a) (h : S = U ∪ V) (hd : Disjoint U V)
    (hf : ∀ i ∈ U, ∀ j ∈ V, f i ≠ f j) :
    bdS n a S + separated f n a S =
      (bdS n a U + separated f n a U) + (bdS n a V + separated f n a V) := by
  have h₁ (i : U) (j : V) := hf _ i.2 _ j.2
  have h₂ (i : V) (j : U) := (h₁ j i).symm
  have he : separated f n a S = separated f n a U + cross n a U V +
      (cross n a V U + separated f n a V) := by
    unfold separated
    simp only [sum_union h hd,Finset.sum_add_distrib,left,right,h₁,h₂,ite_false]
    rfl
  rw [he,cross_symm n a V]
  linarith only [bdS_split hn ha h hd]

lemma same_grid {p q : Site} {s : ℝ} (hu : 1 ≤ u)
    (h : grid u s (triPoint 1 p) = grid u s (triPoint 1 q)) :
    ‖triPoint 1 (p-q)‖ ≤ 2*u := by
  have hp := zero_lt_one.trans_le hu
  rw [Low.triPoint_sub']
  refine Local.norm_le_of_coord fun i => ?_
  let x := triPoint 1 p
  let y := triPoint 1 q
  have he : ⌊x i/u+s⌋ = ⌊y i/u+s⌋ := by
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  change |x i-y i| ≤ u
  rw [← div_le_one hp,show |x i-y i|/u = |(x i-y i)/u| by rw [abs_div,abs_of_pos hp],
    sub_div,abs_le]
  have he' : (⌊x i/u+s⌋:ℝ) = ⌊y i/u+s⌋ := by rw [he]
  constructor <;> linarith [Int.floor_le (x i/u+s),Int.floor_le (y i/u+s),
    Int.lt_floor_add_one (x i/u+s),Int.lt_floor_add_one (y i/u+s),he']

private lemma choose_grid (hn : 2 < n) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u → ∀ S : Finset Site, ∃ s : ℝ,
    separated (grid u s ∘ triPoint 1) n a S ≤ C * S.card * bn n u := by
  obtain ⟨D,hD,h⟩ := cut_lattice hn
  let A := (a/2)^(-n)*4
  have hA : 0 < A := by unfold A; positivity
  refine ⟨D*A,by positivity,fun u hu S => ?_⟩
  have hu' := zero_lt_one.trans_le hu
  let w := fun v : Plane => dcy n (a • v)
  let x := Low.sites 1 S
  let g := fun d => dcy n (triPoint a d) * min 1 (2 * ‖triPoint 1 d‖/u)
  have hg (d) : 0 ≤ g d := mul_nonneg (Low.dcy_pos _ _).le (by positivity)
  obtain ⟨hs,ht⟩ := h u hu A hA.le g hg (by simp [g, Low.triPoint_zero']) (by
    intro d hd
    have h₁ : min 1 (2*‖triPoint 1 d‖/u) ≤ 4 * min 1 (Gen.supN d/u) := by
      refine min_scale (by norm_num) ?_
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith [tri_le_supN d]) hu'.le
    exact (mul_le_mul (dcy_supN hn ha le_rfl hd) h₁ (by positivity) (by positivity)).trans_eq
      (by unfold A; ring))
  have hrow (i : S) : ∑ j : S, g (i.1-j.1) ≤ D*A*bn n u := by
    refine le_trans ?_ ht
    rw [← Low.tsum_site_sub g i.1,Finset.sum_coe_sort S (fun j => g (i.1-j))]
    exact ((Equiv.subLeft _).summable_iff.mpr hs).sum_le_tsum _ fun _ _ => hg _
  have hi : IntegrableOn (pairs w u x) (Ico 0 1) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_split _ _ _).const_mul _
  have hvol : volume (Ico (0:ℝ) 1) = 1 := by simp
  obtain ⟨s,_,hs'⟩ := exists_le_setAverage (by rw [hvol]; norm_num) measure_Ico_lt_top.ne hi
  have hw (i j : S) : w (x i - x j) = dcy n (triPoint a i.1 - triPoint a j.1) := by
    simp only [w,x,Low.sites,smul_sub,← Low.triPoint_scale,mul_one]
  have h₁ : separated (grid u s ∘ triPoint 1) n a S = pairs w u x s := by
    simp only [pairs,hw]
    simp only [splitCost,separated,Function.comp_apply,x,Low.sites,mul_ite,mul_zero,mul_one]
  refine ⟨s,?_⟩
  rw [h₁]
  rw [setAverage_eq,Real.volume_real_Ico_of_le zero_le_one,sub_zero,inv_one,one_smul] at hs'
  refine hs'.trans ((mean_pairs w (fun _ => (Low.dcy_pos _ _).le) hu' x).trans ?_)
  simp only [hw]
  simp only [x,Low.sites,← Low.triPoint_sub']
  refine (Finset.sum_le_sum fun i _ => hrow i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]; ring

def marked (short : Bool) (T : Set Site) (S : Finset Site) : ℝ :=
  if short then 0 else (S.filter (· ∈ T)).card

def blocks (short : Bool) (T : Set Site) (u s : ℝ) (p : Site) :=
  (grid u s (triPoint 1 p), if short = false ∧ p ∈ T then some p else none)

lemma grid_partition (hn : 2 < n) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u → ∀ S : Finset Site, ∀ short : Bool,
    ∀ T : Set Site, ∃ s : ℝ, separated (blocks short T u s) n a S ≤
      C * (S.card * bn n u + marked short T S) := by
  obtain ⟨C,hC,h⟩ := choose_grid hn ha
  obtain ⟨B,hB,hb⟩ := Low.exists_dcy_bound ha hn
  refine ⟨C+2*B,by positivity,fun u hu S short T => ?_⟩
  obtain ⟨s,hs⟩ := h u hu S
  let g := grid u s ∘ triPoint 1
  let f := blocks short T u s
  let d := fun i j : S => dcy n (triPoint a i.1 - triPoint a j.1)
  let r := fun i : S => if short = false ∧ i.1 ∈ T then (1:ℝ) else 0
  have hr (i) : 0 ≤ r i := by unfold r; split <;> norm_num
  have hr' : ∑ i, r i = marked short T S := by
    rw [Finset.sum_coe_sort S (fun i => if short = false ∧ i ∈ T then (1:ℝ) else 0)]
    cases short <;> simp [marked,Finset.sum_boole]
  have h₁ : ∑ i, ∑ j, r i * d i j ≤ marked short T S * B := by
    rw [← hr',Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hb (triPoint a i.1))) (hr i)
    rw [Finset.sum_coe_sort S (fun j => dcy n (triPoint a i.1-triPoint a j))]
    exact (Low.summable_dcy ha hn _).sum_le_tsum _ fun _ _ => (Low.dcy_pos _ _).le
  have h₂ : (∑ i, ∑ j, r j * d j i) ≤ marked short T S * B := by rw [Finset.sum_comm]; exact h₁
  have h₃ (i j : S) : (if f i.1 = f j.1 then 0 else d i j) ≤
      (if g i.1 = g j.1 then 0 else d i j) + r i * d i j + r j * d j i := by
    have hd : 0 ≤ d i j := (Low.dcy_pos _ _).le
    rw [show d j i = d i j from Low.dcy_sub_comm _ _ _]
    unfold r f blocks g
    simp only [Prod.mk.injEq, Function.comp_apply]
    split_ifs <;> first | linarith | grind
  refine ⟨s,(Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h₃ i j).trans ?_⟩
  simp only [Finset.sum_add_distrib]
  have hm : 0 ≤ marked short T S := by unfold marked; split <;> positivity
  change separated g n a S + _ + _ ≤ _
  linarith only [hs,h₁,h₂,mul_nonneg hC.le hm, mul_nonneg
    (mul_nonneg hB.le (Nat.cast_nonneg (α := ℝ) S.card)) (bn_pos n hu).le]

end LJ.Exp.Finite.Exact
