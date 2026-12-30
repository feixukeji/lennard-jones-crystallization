import LJExp.Finite.Exact.Cut
import LJExp.Finite.Exact.Hard
import LJExp.Finite.Comparisons

/-! # The free and frozen weights in a grid piece -/

open MeasureTheory Filter Set
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site im EF HexS cI)
open LowStatement (confs)
open Pinned (ee ee_mono)

variable {N : ℕ} {m n ℓ a β τ θ μ u s : ℝ}
  {Λ : Set Plane} {S : Finset Site}

lemma count_im {I : Type} {x : Fin N → Plane} {y : I → Plane} {Y : Set Plane}
    (hl : 0 < ℓ) (hx : Function.Injective x) (hy : Function.Injective y)
    (r : Fin N → I) (hr : ∀ i, y (r i) = x i) (he : (im x : Set Plane) ∪ Y = range y) :
    (∑ z ∈ im x, bad ℓ τ Y (im x) z) = hexCount τ (Gen.resc ℓ y) r := by
  rw [hexCount,Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_boole]
  conv_lhs => arg 1; unfold im
  rw [Finset.sum_image hx.injOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : HexS ℓ τ (range y) (y (r i)) ↔ Local.Hexagonal τ (Gen.resc ℓ y) (r i) :=
    ⟨labelled_hex hl hy, Low.hexS_of_hexagonal hl hy⟩
  rw [bad, he,← hr,h,ite_not]

lemma free_score (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) {x : Fin N → Plane}
    (hx : Function.Injective x) :
    score m n β ℓ τ θ μ ∅ 0 (im x) =
      μ*N + (-β*Gen.energy m n x + θ*β*failures ℓ τ x) := by
  have he : (im x : Set Plane) ∪ ∅ = range x := by ext; simp [Low.mem_im]
  rw [score_eq,Low.EF_im hn hm hx,count_im hl hx hx id (fun _ => rfl) he,Low.card_im hx,
    Fintype.card_fin]
  simp only [Pi.zero_apply,Finset.sum_const_zero,add_zero,failures]; ring

lemma free_translate (m n β ℓ τ θ μ : ℝ) (v : Plane) {I : Type} [Fintype I] (x : I → Plane) :
    localWeight m n β ℓ τ θ μ ∅ 0 (im fun i => x i + v) = localWeight m n β ℓ τ θ μ ∅ 0 (im x) := by
  let X := im x
  have he : im (fun i => x i+v) = X.image (· + v) := by unfold X im; rw [Finset.image_image]; rfl
  have hi : Function.Injective (· + v) := add_left_injective _
  have hh (z : Plane) : HexS ℓ τ ((· + v) '' (X : Set Plane)) (z+v) ↔ HexS ℓ τ X z := by
    refine ⟨fun h => ?_,Low.HexS.translate v⟩
    have h₁ := h.translate (-v)
    simpa only [image_image,add_neg_cancel_right,image_id',add_neg_cancel_right] using h₁
  rw [localWeight,localWeight,he,score_eq,score_eq,Finset.card_image_of_injective _ hi]
  simp only [EF,Finset.sum_image hi.injOn,add_sub_add_right_eq_sub,bad,union_empty,Finset.coe_image,
    hh,Pi.zero_apply,Finset.sum_const_zero]
  rfl

theorem free_square (d : Dictionary.Box) (hn : 2 < d.n) (hm : d.n < d.m)
    (hl : 0 < d.ℓ) (τ θ μ : ℝ) :
    cI (Local.square 0 d.L) (localWeight d.m d.n d.β d.ℓ τ θ μ ∅ 0) =
      squareSum d τ θ μ := by
  unfold cI squareSum
  refine tsum_congr fun N => ?_
  rw [rewarded,mul_left_comm,← lintegral_const_mul' _ _ (show ee _ ≠ ⊤ from ENNReal.ofReal_ne_top)]
  refine congrArg (_ * ·) (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae Low.ae_injective] with x hx
  change localWeight _ _ _ _ _ _ _ _ _ (im x) = ee _ * ee _
  rw [localWeight,free_score hn hm hl hx,ee_add]

lemma tile_subset {j : Site} (hu : 0 < u) :
    tile Λ u s j ⊆ (· + !₂[(s-j.1)*u,(s-j.2)*u]) ⁻¹' Local.square 0 u := by
  rintro x ⟨_,rfl⟩ i
  have step (y : ℝ) : 0 ≤ y+(s-⌊y/u+s⌋)*u ∧ y+(s-⌊y/u+s⌋)*u < u := by
    have h₁ := mul_le_mul_of_nonneg_right (Int.floor_le (y/u+s)) hu.le
    have h₂ := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (y/u+s)) hu
    rw [add_mul,div_mul_cancel₀ _ hu.ne'] at h₂
    rw [add_mul,div_mul_cancel₀ _ hu.ne'] at h₁
    constructor <;> linarith
  fin_cases i <;> simp [grid,step]

theorem free_tile (d : Dictionary.Box) (hn : 2 < d.n) (hm : d.n < d.m)
    (hl : 0 < d.ℓ) (hu : 0 < d.L) (τ θ μ : ℝ) (j : Site) :
    cI (tile Λ d.L s j) (localWeight d.m d.n d.β d.ℓ τ θ μ ∅ 0) ≤ squareSum d τ θ μ := by
  rw [← free_square d hn hm hl]
  refine (Low.cI_mono_set (tile_subset hu) _).trans_eq ?_
  exact Low.cI_translate _ _ fun I _ x => free_translate _ _ _ _ _ _ _ _ x

def frozenSites (ℓ : ℝ) (S : Finset Site) : Set Plane :=
  range (fun p : {p : Site // p ∉ S} => triPoint ℓ p.1)

def frozenPotential (m n ℓ : ℝ) (S : Finset Site) (x : Plane) :=
  ∑' p : {p : Site // p ∉ S}, Gen.V m n ‖x-triPoint ℓ p.1‖

lemma potential_lb (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (S : Finset Site) :
    ∃ A : ℝ, ∀ x, -A ≤ frozenPotential m n ℓ S x := by
  obtain ⟨A,hA,h⟩ := Low.V_ge_dcy hn hm
  obtain ⟨B,_,hb⟩ := Low.exists_dcy_bound hl hn
  refine ⟨A*B,fun x => ?_⟩
  have h₁ : (∑' p : {p : Site // p ∉ S}, Low.dcy n (x-triPoint ℓ p.1)) ≤ B := by
    rw [Low.tsum_notMem (Low.summable_dcy hl hn x) S]
    exact (sub_le_self _ (Finset.sum_nonneg fun _ _ => (Low.dcy_pos _ _).le)).trans (hb x)
  refine (neg_le_neg (mul_le_mul_of_nonneg_left h₁ hA)).trans ?_
  rw [← tsum_mul_left,← tsum_neg]
  exact Summable.tsum_le_tsum (fun _ => h _) ((((Low.summable_dcy hl hn x).subtype _).mul_left _).neg)
    ((Low.summable_V hn hm hl x).subtype _)

lemma frozen_score (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) {x : Fin N → Plane}
    (hx : Function.Injective x) (hy : Function.Injective (Local.withFrozen ℓ S x)) :
    score m n β ℓ τ θ μ (frozenSites ℓ S) (frozenPotential m n ℓ S) (im x) =
      μ*N + (-β*frozenE m n ℓ S x + θ*β*frozenHex ℓ τ S x) := by
  have he : (im x : Set Plane) ∪ frozenSites ℓ S = range (Local.withFrozen ℓ S x) := by
    ext z
    simp only [mem_union,Finset.mem_coe,Low.mem_im,frozenSites,mem_range]
    constructor
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨Sum.inl i,rfl⟩
      · exact ⟨Sum.inr i,rfl⟩
    · rintro ⟨i|i,rfl⟩
      · exact .inl ⟨i,rfl⟩
      · exact .inr ⟨i,rfl⟩
  rw [score_eq,Low.EF_im hn hm hx,count_im hl hx hy Sum.inl (fun _ => rfl) he,Low.card_im hx,
    Fintype.card_fin, Low.im, Finset.sum_image hx.injOn]
  unfold frozenPotential frozenE frozenHex; ring

def band (β c L E : ℝ) (U H : (Fin N → Plane) → ℝ) :=
  {x | U x - c ≤ L*N/β ∧ N*E < H x}

/-- Hard walls: a pointwise-average cut on precisely the set in `Core`. -/
theorem hard_band_cut (hn : 2 < n) (hm : n < m) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ {ρ k : ℝ}, 0 < ρ → ∀ {N : ℕ}, 1 ≤ N → ∀ {Λ : Set Plane}, Local.HardBox ρ k N Λ →
    ∀ {β θ u : ℝ}, 1 ≤ β → 0 ≤ θ → 1 ≤ u → ∀ τ μ L E : ℝ, 0 < L →
      let a := Gen.spacing m n
      let U := Gen.energy m n (N := N)
      let H := wallHex m n τ (N := N)
      ee (μ*N - β*(C*(L+D)+16*θ*a)*N*bn n u) *
          rewardOn β θ Λ U H (band β (N*Gen.e m n) L E U H) ≤
        cutProduct Λ u (localWeight m n β a τ θ μ ∅ 0) := by
  obtain ⟨C,D,hC,hD,h⟩ := cut_reward hn hm
  refine ⟨C,D+|Gen.e m n|,hC,by positivity,?_⟩
  intro ρ k hρ N hN Λ hΛ β θ u hb ht hu τ μ L E hL a U H
  have he := Low.hard_ens hn hm hρ hN hΛ 0
  have hl := Gen.spacing_pos hn hm
  have hH : Measurable H :=
    measurable_hexCount _ (fun x => Gen.resc a x) (fun i => by unfold Gen.resc; fun_prop) id
  rw [show L+(D+|Gen.e m n|) = L+|Gen.e m n|+D by ring]
  refine h he.meas he.fin he.mU hH (zero_lt_one.trans_le hb) ht hl hu τ μ ∅ 0
    ⟨0,fun _ => by simp⟩ ?_ _ _ ?_
  · filter_upwards [ae_restrict_of_ae Low.ae_injective] with x hx
    exact (free_score hn hm hl hx).symm.le
  · intro x hx
    have h₁ := hx.1.trans (div_le_self (by positivity) hb)
    change U x ≤ _
    linarith only [h₁,mul_le_mul_of_nonneg_left (le_abs_self (Gen.e m n)) (Nat.cast_nonneg (α := ℝ) N)]

/-- Frozen walls: the exterior field remains inside each local grand
integral. The only price of splitting the mobile variables is `O(N b_n(u))`. -/
theorem frozen_band_cut (hn : 2 < n) (hm : n < m) (ha : 0 < a) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {ℓ : ℝ}, a ≤ ℓ → ℓ ≤ Gen.spacing m n →
    ∀ {S : Finset Site}, S.Nonempty → ∀ {Λ : Set Plane}, MeasurableSet Λ → Local.FrozenBox ℓ S Λ →
    ∀ {β θ u : ℝ}, 1 ≤ β → 0 ≤ θ → 1 ≤ u → ∀ τ μ L E : ℝ, 0 < L →
      let U := frozenE m n ℓ S (N := S.card)
      let H := frozenHex ℓ τ S (N := S.card)
      ee (μ*S.card - β*(C*(L+D)+16*θ*ℓ)*S.card*bn n u) *
          rewardOn β θ Λ U H (band β (frozenRef m n ℓ S) L E U H) ≤
        cutProduct Λ u (localWeight m n β ℓ τ θ μ (frozenSites ℓ S) (frozenPotential m n ℓ S)) := by
  obtain ⟨C,D,hC,hD,h⟩ := cut_reward hn hm
  obtain ⟨B,hB,h₁⟩ := energy_from_frozen hn hm ha
  refine ⟨C,B+D,hC,by positivity,?_⟩
  intro ℓ hℓ hle S hS Λ hΛm hΛ β θ u hb ht hu τ μ L E hL U H
  have hl := ha.trans_le hℓ
  have he := (frozen_ensemble hn hm hl hle hS hΛm hΛ).1
  have hu' : U = Low.HB m n ℓ S := by funext x; unfold U; rw [frozenE,← Low.HF_energy hn hm]; rfl
  have hU : Measurable U := hu'.symm ▸ he.mU
  have hH : Measurable H := measurable_hexCount τ (fun x => Gen.resc ℓ (Local.withFrozen ℓ S x))
    (fun i => by rcases i with j|j <;> simp only [Gen.resc,Local.withFrozen,Sum.elim_inl,
      Sum.elim_inr] <;> fun_prop) Sum.inl
  rw [← add_assoc L]
  refine h hΛm he.fin hU hH (zero_lt_one.trans_le hb) ht hl hu τ μ _ _
    (potential_lb hn hm hl S) ?_ _ _ ?_
  · filter_upwards [ae_restrict_of_ae Low.ae_injective, frozen_ae hl hΛm hΛ] with x hx hy
    exact (frozen_score hn hm hl hx hy).symm.le
  · intro x hx
    have h₂ := hx.1.trans (div_le_self (by positivity) hb)
    rw [hu'] at h₂
    refine (h₁ ℓ hℓ S x).trans ?_
    rw [add_mul]; exact add_le_add h₂ le_rfl

end LJ.Exp.Finite.Exact
