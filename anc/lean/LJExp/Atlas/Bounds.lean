import LJExp.Atlas.Compare

/-! # Uniform costs, independent of the graph size -/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Gap Vibration
open Labels (Stars Flag Locked)
open LJ.Exp.Euclidean (squares)

variable {I J : Type} [Fintype I] [Fintype J] {P K : I → Prop} {y : I → Plane}
  {q n ℓ a b c R B D A ε : ℝ} {M : ℕ} (s : Stars P q y)

def shrink {R R' : ℝ} (s : Stars (far K y R) q y) (h : R' ≤ R) :
    Stars (far K y R') q y where
  ν := s.ν
  small := s.small
  near_ok := by
    rintro i ⟨j,hj,hi⟩
    obtain ⟨k,hk,hkj⟩ := not_not.mp hj
    exact s.near_ok i ⟨j,not_not.mpr ⟨k,hk,
      hkj.trans (mul_le_mul_of_nonneg_right h aLJ_pos.le)⟩,hi⟩

omit [Fintype I] in
lemma free_active (hr : 0 ≤ R) (i : I) (hi : ¬K i) : ¬far K y R i :=
  not_not.mpr (Labels.center_near hi hr)

include s in
omit [Fintype I] in
lemma active_buffer : Buffered P y := by
  intro i hi j hj
  exact ⟨_,Labels.relax (s.near_ok j ⟨i,hi,hj.trans (by linarith [aLJ_pos])⟩) s.small⟩

lemma sum_bound (f : J → Plane) (i : J) : ‖f i‖^2 ≤ squares f :=
  single_le_sum (f := fun i => ‖f i‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)

lemma intrinsic_le (u : I → Plane) (h : ∀ i, ‖u i‖^2 ≤ D) :
    Intrinsic.gradient s u ≤ 4*Fintype.card (Flag I)*D := by
  let v : NZ := ⟨(1,0),by simp⟩
  refine (sum_le_sum (s := univ) fun z _ => (step_sq s z v u).trans
    (show _ ≤ 4*D by linarith only [h z.1,h (target s z v)])).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]; ring

lemma physical_le (u : I → Plane) (h : ∀ i, ‖u i‖^2 ≤ D) (hd : 0 ≤ D) :
    shortSq y (physical s u) ≤ 4*(Fintype.card I:ℝ)^2*D := by
  refine le_trans (b := ∑ _ : I, ∑ _ : I, 4*D) ?_ ?_
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [short]
    split
    · exact (physical_sq s u i j).trans (by linarith only [h i,h j])
    positivity
  rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
  exact le_of_eq (by ring)

omit [Fintype I] in
lemma retained_estimate (e : J ↪ I) (T : (J → Plane) →L[ℝ] (I → Plane))
    (ha : ∀ i, K i ↔ i ∉ Set.range e) (he : ∀ x i, T x (e i) = x i)
    (ht : ∀ x, Locked K (T x)) (x : J → Plane) (i : I) : ‖T x i‖^2 ≤ squares x := by
  by_cases hi : K i
  · rw [ht x i hi,norm_zero,zero_pow (by decide : 2 ≠ 0)]; exact Euclidean.squares_nn _
  obtain ⟨j,rfl⟩ := not_not.mp (mt (ha i).mpr hi)
  rw [he]; exact sum_bound _ _

lemma cost_weight (hn : 2 < n) (hl : 0 < ℓ) (hle : ℓ ≤ A)
    (hp : ∀ i, ¬K i → ¬P i) (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (M : ℕ) :
    totalWeight s K n ℓ M ≤ (16*A^2+40)*weightSum n*budget K q y := by
  have := weightSum_nonneg n
  have := budget_nn K q y
  exact (total_cost s hp hl hs hn M).trans (by gcongr)

def weightPrice (A n : ℝ) := (16*A^2+40)*weightSum n*10000

def charge (n a A B D c b C : ℝ) :=
  let ε := stepPrice c n
  (price D ε a/12 * weightPrice A n + (D+D^2/ε)*C) * (2*Deformation.variance b 2) +
    B^2*(weightSum n/b)*4*weightPrice A n/(2*c)/12

lemma charge_pos {C : ℝ} (hD : 0 < D) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hC : 0 < C) (n A B : ℝ) : 0 < charge n a A B D c b C := by
  have := weightSum_nonneg n
  have := stepPrice_pos hc n
  have := unitCost_pos hD (stepPrice_pos hc n)
  have := variance_pos hb (by norm_num : (0:ℝ) < 2)
  unfold charge price weightPrice
  dsimp only
  positivity

lemma price_mono (hD : 0 < D) (he : 0 < ε) (ha : 0 < a) (hle : a ≤ ℓ) :
    price D ε ℓ ≤ price D ε a := by
  have := unitCost_pos hD he
  have := ha.trans_le hle
  unfold price; gcongr

theorem uniform_cost (hn : 2 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hD : 0 < D)
    (A B : ℝ) :
    ∃ J : ℝ, 0 < J ∧ ∀ {I : Type} [Fintype I] [DecidableEq I] {y : I → Plane}
      {P K : I → Prop} {q ℓ R : ℝ}, a ≤ ℓ → ℓ ≤ A → 0 ≤ R →
      ∀ (s : Stars P q y), (∀ i, ¬K i → ¬P i) →
      (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) → ∀ M : ℕ,
      transferCost s K n ℓ B D c b R M ≤
        J*(Labels.kCount K + Labels.strain q y)*R := by
  obtain ⟨C,hC,hm⟩ := missing_sum hn (by norm_num : (1:ℝ) ≤ 200)
  refine ⟨_,charge_pos hD ha hb hc hC n A B,?_⟩
  intro I inst de y P K q ℓ R hl hle hr s hp hs M
  let U := (Labels.kCount K:ℝ) + Labels.strain q y
  have h₀ : (pinsOf K).card = Labels.kCount K := by rw [Labels.kCount,Fintype.card_subtype]; rfl
  have h₁ : missWeight K y n ≤ C*U := by
    refine (miss_le K (hm _ _ hs)).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [h₀]; exact le_add_of_nonneg_right (Labels.strain_nonneg _ _)
  have h₂ : totalWeight s K n ℓ M ≤ weightPrice A n * U :=
    (cost_weight s hn (ha.trans_le hl) hle hp hs M).trans_eq (by unfold weightPrice U budget; ring)
  let ε := stepPrice c n
  have he := stepPrice_pos hc n
  have h₃ := unitCost_pos hD he
  have h₄ := weightSum_nonneg n
  have h₅ : Deformation.variance b (2*R) = Deformation.variance b 2 * R := by
    unfold Deformation.variance; ring
  have h₆ := price_mono hD he ha hl
  have h₇ := variance_pos hb (by norm_num : (0:ℝ) < 2)
  have h₈ : 0 ≤ price D ε a := by unfold price ε; positivity
  have h₉ := totalWeight_nn s K n ℓ M
  unfold transferCost
  dsimp only
  rw [h₅]
  refine le_trans (b := (price D ε a/12*(weightPrice A n*U) + (D+D^2/ε)*(C*U)) *
    (2*(Deformation.variance b 2*R)) +
    B^2*(weightSum n/b)*(4*R)*(weightPrice A n*U)/(2*c)/12) ?_ (le_of_eq ?_)
  · unfold ε at *
    gcongr
  unfold charge U ε
  dsimp only; ring

end LJ.Exp.Atlas
