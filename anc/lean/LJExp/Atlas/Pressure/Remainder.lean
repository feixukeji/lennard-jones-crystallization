import LJExp.Atlas.Pressure.Tail

/-! # Removing the long bonds from the coupled equation -/

open Finset MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation LJ.Exp.Euclidean
open Labels (Flag Stars)
open LJ.Low (Site)

variable {I J : Type} [Fintype I] [Fintype J] {K : I → Prop} {y : I → Plane} {q R : ℝ}
  {M L N : ℕ} [NeZero M] {m n κ β ℓ B C r : ℝ} {χ : ℝ → ℝ}
  {z : Flag I}

lemma box_tile (L : ℕ) : Gap.box L = tile (-L,-L) (2*L+1) := by
  ext i; simp only [Gap.mem_box,tile,mem_product,axis,mem_Ico]; omega

@[simp] lemma box_card (L : ℕ) : (Gap.box L).card = (2*L+1)^2 := by rw [box_tile,tile_card]

lemma sq_box (L : ℕ) (D : Site → Plane) :
    (∑ a : Square L, ‖D a.1‖^2) = sq (Gap.box L) D := by
  exact Finset.sum_attach _ (fun i => ‖D i‖^2)

lemma sq_nn (s : Finset Site) (D : Site → Plane) : 0 ≤ sq s D :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma sq_mono {s t : Finset Site} (h : s ⊆ t) (D : Site → Plane) : sq s D ≤ sq t D :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

variable (s : Stars (Gap.far K y R) q y)
  (hs : ∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) (hq : q ≤ 1/10000) (hR : 0 ≤ R)
  (hz : deep K y z.1 (100*(3*L:ℕ)+40))
  (e : J ↪ I) (T : (J → Plane) →L[ℝ] (I → Plane))
  (he : ∀ i, K i ↔ i ∉ Set.range e) (hT : ∀ x j, T x (e j) = x j)
  (ht : ∀ x, Labels.Locked K (T x))
  (E : Chart (Square (3*L)) J)
  (hi : ∀ a, e (E.index a) = (Gap.move s a.1 z).1)
  (hf : ∀ a, E.frame a = (frame (Gap.move s a.1 z)).symm)
  (hM : 16*(3*L) ≤ M)

set_option maxHeartbeats 700000 in
include hs hq hR hz he hT ht hi hf hM in
theorem remainder {μ : Measure (Pair J (Tor M))} (hL : 1 ≤ L)
    (hχ : IsCutoff χ) (hk : 0 < κ) (hk' : κ ≤ 1/8) (hb : 0 < β) (hl : 0 < ℓ)
    (hB : 0 < B) (hC : 0 < C)
    (hw : ∀ v, ∀ x d, |work m n χ κ β ℓ v x d| ≤ B*Vibration.wt n v*‖x‖*‖d‖)
    (h₁ : ∀ v ∈ cut M, ∀ j, Mean μ (fun x => ‖Intrinsic.step s (T (left x)) j v.1‖^2)
      (C*scale v))
    (h₂ : ∀ v ∈ cut M, ∀ j, Mean μ (fun x => ‖diff (right x) v.1 j‖^2) (C*scale v))
    (hN : N ≤ L) (hr : 0 < r) :
    ∃ H, Mean μ H (50*B*C*loss n (cut M \ cut N)*(L:ℝ)^2/r) ∧
      ∀ x (D : Site → Plane), supported L D →
      1/2 * (localWork m n χ κ β ℓ N L (field s z (T (left x))) D -
        localWork m n χ κ β ℓ N L (periodic M (right x)) D) ≤
      drive E (torChart hM) (model m n χ κ β ℓ M s T) (Kper m n χ κ β ℓ M) x (restrict _ D) +
        H x + 2*B*loss n (cut M \ cut N)*r * sq (Gap.box (2*L)) D := by
  let b := cut M \ cut N
  let i := fun t : Square (2*L) × Fin 6 => flagAt s z t.1.1 t.2
  let j := fun a : Square (2*L) => offset M a.1
  have h₂M : 16*(2*L) ≤ M := by omega
  obtain ⟨Y,hY,hg⟩ := long_bound i (flags_inj s hs hq hR hz)
    (fun v => Gap.move s v.1) b (fun x v a => Intrinsic.step s (T (left x)) a v.1)
    hB hw (fun v hv => h₁ v (mem_sdiff.mp hv).1) hr
  obtain ⟨Z,hZ,htor⟩ := long_bound j (offset_inj h₂M)
    (fun v => Equiv.addRight (offset M v.1)) b (fun x v a => diff (right x) v.1 a)
    hB hw (fun v hv => h₂ v (mem_sdiff.mp hv).1) hr
  refine ⟨_,((hY.mul (by norm_num : (0:ℝ) ≤ 1/12)).add
    (hZ.mul (by norm_num : (0:ℝ) ≤ 1/2))).mono ?_,?_⟩
  · have hL' : 1 ≤ (L:ℝ) := by exact_mod_cast hL
    have hc : (Fintype.card (Square (2*L)):ℝ) ≤ 25*(L:ℝ)^2 := by
      rw [Fintype.card_coe,box_card]; push_cast
      nlinarith
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    have hn := loss_nn n b
    change _ ≤ 50*B*C*loss n b*(L:ℝ)^2/r
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hc hn]
  intro x D hd
  let U := T (E.put (restrict _ D))
  let V := embed hM D
  have hu (a) (ha : Intrinsic.read U a ≠ 0) : a ∈ Set.range i := by
    obtain ⟨u,hu,k,he⟩ := graph_support s e T he hT ht E hi hd ha
    exact ⟨(⟨u,mono_box (by omega : L ≤ 2*L) hu⟩,k),he⟩
  have hv (a) (ha : V a ≠ 0) : a ∈ Set.range j := by
    obtain ⟨u,hu,he⟩ := embed_out hM hd ha
    exact ⟨⟨u,mono_box (by omega : L ≤ 2*L) hu⟩,he⟩
  have e₁ (a : Square (2*L)) (k : Fin 6) : ‖Intrinsic.read U (i (a,k))‖ = ‖D a.1‖ := by
    change ‖Intrinsic.read U (Labels.turn k (Gap.move s a.1 z))‖ = _
    rw [Intrinsic.read_turn,Local.norm_rp]
    exact congrArg norm (chart_put s e T hT hi hf (restrict _ D) ⟨a.1,mono_box (by omega) a.2⟩)
  have e₂ (a : Square (2*L)) : V (j a) = D a.1 := embed_at hM D (mono_box (by omega) a.2)
  have g := (abs_le.mp (hg x (Intrinsic.read U) hu)).1
  have t := (abs_le.mp (htor x V hv)).2
  rw [Fintype.sum_prod_type] at g
  simp only [e₁,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,← mul_sum,sq_box] at g
  simp only [e₂,sq_box] at t
  rw [drive_split m n hχ hk hk' hb hl s hs hq hR hz e T he hT ht E hi hf hM hN x hd]
  unfold graphWork torWork
  rw [sum_comm (s := univ) (t := cut M \ cut N)]
  change -(Y x + 2*B*loss n b*r*(6*sq (Gap.box (2*L)) D)) ≤
    ∑ v ∈ b, ∑ a, work m n χ κ β ℓ v (Intrinsic.step s (T (left x)) a v.1)
      (Intrinsic.step s U a v.1) at g
  change (∑ v ∈ b, ∑ a, work m n χ κ β ℓ v (diff (right x) v.1 a) (diff V v.1 a)) ≤
    Z x + 2*B*loss n b*r*sq (Gap.box (2*L)) D at t
  unfold U b at g
  unfold V b at t
  linarith only [g,t]

end LJ.Exp.Atlas.Pressure
