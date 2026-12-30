import LJExp.Atlas.Bounds

/-! # Uniform physical-to-intrinsic free energy comparison

The radii and the tolerances precede the size of the graph, temperature
and mass. The lattice cutoff can be any integer above the fixed
threshold and twenty times the physical diameter in lattice units.
-/

open Finset Set Filter MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Gap Vibration
open Labels (Stars Flag Locked)
open LJ.Exp.Euclidean (potential prob value)

variable {m n tp : ℝ} {χ : ℝ → ℝ}

section
variable {I : Type} [Fintype I] {K : I → Prop} {y : I → Plane} {q r R : ℝ}
  (s : Stars (far K y r) q y) (hr : R ≤ r)

omit [Fintype I] in
lemma shrink_move (v : Low.Site) : move (shrink s hr) v = move s v := by
  unfold move
  generalize path v = l
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [walk,walk,ih]; rfl

lemma shrink_energy (m n : ℝ) (χ : ℝ → ℝ) (κ β ℓ : ℝ)
    (bonds : Labels.Flag I → Finset NZ) (u : I → Plane) :
    Intrinsic.energy m n χ κ β ℓ (shrink s hr) bonds u =
      Intrinsic.energy m n χ κ β ℓ s bonds u := by
  simp only [Intrinsic.energy,Intrinsic.step,shrink_move]

lemma shrink_gradient (u : I → Plane) :
    Intrinsic.gradient (shrink s hr) u = Intrinsic.gradient s u := by
  simp only [Intrinsic.gradient,Intrinsic.step,shrink_move]

end

set_option maxHeartbeats 1600000 in
theorem compare_uniform (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∃ R q₀ C A B : ℝ, 4 ≤ R ∧ 0 < q₀ ∧ q₀ ≤ 1/10000 ∧
      0 < C ∧ 0 < A ∧ 0 < B ∧ ∀ᶠ M : ℕ in atTop,
      ∀ {β t : ℝ}, 0 < β → t ∈ Icc 1 tp →
      let ℓ := ell m n t
      let W := Wz m n χ κ β
      ∃ L : Response, Expansion W n ℓ A L ∧ Forces W n ℓ B ∧
      ∀ {N : ℕ} {J : Type} [Fintype J] {Y : Fin N → Plane} {K : Fin N → Prop}
        {q r H u : ℝ}, 0 < q → q ≤ q₀ → R ≤ r → 0 ≤ H → 0 < u →
        let y := Gen.resc ℓ Y
        (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) → clean K y q r →
        (∀ i j, length y i j ≤ H) → 20*H ≤ M → (∃ i, K i) →
        ∀ (s : Stars (far K y r) q y) (e : J ↪ Fin N)
          (T : (J → Plane) →L[ℝ] (Fin N → Plane)),
          (∀ i, K i ↔ i ∉ range e) → (∀ x i, T x (e i) = x i) → (∀ x, Locked K (T x)) →
          let F := model m n χ κ β ℓ M s T
          let G := actual m n χ κ β Y s T
          value G u ≤ value F u -
            (∫ x, first s W ℓ L M (pulled T x) ∂prob (potential F u)) +
            C*(Labels.kCount K + Labels.strain q y)*logScale H := by
  let a := ell m n tp
  have ha : 0 < a := ell_pos hn hm (one_pos.trans htp)
  obtain ⟨k₁,c,hk₁,hc,h₁⟩ := physical_gap hn hm hχ htp
  obtain ⟨k₂,c',hk₂,_,hc',h₂⟩ := physical_upper hn hm hχ ha
  obtain ⟨k₃,b,b',hk₃,hb,hb',R₃,q₃,hR₃,hq₃,_,N₀,_,h₃⟩ := Intrinsic.intrinsic_gap hn hm hχ htp
  obtain ⟨k₄,B,hk₄,hk₈,hB,h₄⟩ := regular_pairs hn hm hχ ha
  refine ⟨min (min k₁ k₂) (min k₃ k₄),by positivity,?_⟩
  intro κ hk hk'
  simp only [le_min_iff] at hk'
  obtain ⟨R₁,q₁,hR₁,hq₁,_,h₅⟩ := h₁ κ hk hk'.1.1
  obtain ⟨A,hA,h₆⟩ := expansion hn hm hχ hk (hk'.2.2.trans hk₈) ha
  let D := max A (B*multiplier n)
  have hD : 0 < D := hA.trans_le (le_max_left _ _)
  obtain ⟨C,hC,h₇⟩ := uniform_cost hn ha hb hc hD (Gen.spacing m n) B
  refine ⟨max R₁ R₃,min (min q₁ q₃) (1/10000),C,A,B,hR₁.trans (le_max_left _ _),
    by positivity,min_le_right _ _,hC,hA,hB,?_⟩
  filter_upwards [eventually_ge_atTop N₀] with M hM
  intro β t hβ ht ℓ W
  have hle : a ≤ ℓ := ell_lower hn hm (one_pos.trans_le ht.1) ht.2
  have hl := ha.trans_le hle
  have hw : uniform W n ℓ B := fun _ hd => h₄ hk hk'.2.2 hβ hle hd
  obtain ⟨L,hL⟩ := h₆ hβ hle
  refine ⟨L,hL,hw.forces hl,?_⟩
  intro N J inst Y K q r H u hq hq' hr hH hu y hs hd hdiam hsize pin s e T hK he ht' F G
  simp only [le_min_iff] at hq'
  obtain ⟨hr₁,hr₃⟩ := max_le_iff.mp hr
  have hfree : ∀ i, ¬K i → ¬far K y r i := free_active (by linarith)
  have hbuf : Buffered K y := hd.mono s.small (by linarith : 2 ≤ r)
  have hκ := hk'.2.2.trans hk₈
  have hin : Function.Injective Y := by
    intro i j eq
    by_contra hne
    have hh := hs i j hne
    unfold y at hh
    rw [Gen.resc,Gen.resc,eq,sub_self,norm_zero] at hh
    exact (half_pos aLJ_pos).not_ge hh
  have hT : Function.Injective T := by
    intro x w eq
    funext i
    rw [← he x i,← he w i,eq]
  have bound := retained_estimate e T hK he ht'
  have sub : cut N₀ ⊆ cut M := by
    intro v hv
    exact mem_cut.mpr ((mem_cut.mp hv).trans (by gcongr))
  have hcF : ContDiff ℝ 2 F := model_smooth s T m n hχ hk hκ hβ hl M
  have hcG : ContDiff ℝ 2 G := actual_smooth s T m n hχ hk hκ hβ hin
  have hfg (x w : J → Plane) :
      0 ≤ F w ∧ b*Intrinsic.gradient s (T w) ≤ F (x+w)+F (x-w)-2*F x ∧
      F (x+w)+F (x-w)-2*F x ≤ b'*(4*Fintype.card (Labels.Flag (Fin N)))*Euclidean.squares w := by
    obtain ⟨lo,_,low,hi⟩ := h₃ hk hk'.2.1 hβ ht hq hq'.1.2 hs
      (shrink s hr₃) (fun _ => cut M) (fun _ => sub) _ _ (ht' x) (ht' w)
    simp only [shrink_gradient,shrink_energy] at lo low hi
    simp only [F,model,map_add,map_sub]
    refine ⟨(mul_nonneg hb.le (Intrinsic.gradient_nn _ _)).trans lo,low,hi.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left (intrinsic_le s _ (bound w)) hb'.le).trans_eq
      (mul_assoc ..).symm
  have hgg (x w : J → Plane) :
      0 ≤ G w ∧ c*shortSq y (physical s (T w)) ≤ G (x+w)+G (x-w)-2*G x ∧
      G (x+w)+G (x-w)-2*G x ≤ c'*(4*(Fintype.card (Fin N):ℝ)^2)*Euclidean.squares w := by
    have lock (z) := locked_physical s (ht' z)
    obtain ⟨lo,low⟩ := h₅ hβ ht Y K hs (hd.mono hq'.1.1 hr₁) _ _ (lock x) (lock w)
    have hi := (h₂ hk hk'.1.2 hβ hle Y K hs hbuf (physical s (T x)) _ (lock w)).2
    change 0 ≤ _ ∧ _ ≤ Comparison.vibrationEnergy _ _ _ _ _ Y (place s (T (x+w))) +
      Comparison.vibrationEnergy _ _ _ _ _ Y (place s (T (x-w))) - _ ∧
      Comparison.vibrationEnergy _ _ _ _ _ Y (place s (T (x+w))) +
      Comparison.vibrationEnergy _ _ _ _ _ Y (place s (T (x-w))) - _ ≤ _
    simp only [map_add,map_sub]
    refine ⟨(mul_nonneg hc.le (shortSq_nn _ _)).trans lo,low,(abs_le.mp hi).2.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left (physical_le s _ (bound w) (Euclidean.squares_nn _))
      hc'.le).trans_eq (mul_assoc ..).symm
  have sf := Euclidean.smooth_potential hcF hu fun x w =>
    ⟨(mul_nonneg hb.le (Intrinsic.gradient_nn _ _)).trans (hfg x w).2.1,(hfg x w).2.2⟩
  have sg := Euclidean.smooth_potential hcG hu fun x w =>
    ⟨(mul_nonneg hc.le (shortSq_nn _ _)).trans (hgg x w).2.1,(hgg x w).2.2⟩
  exact (compare hn hl hu hB (le_max_right _ _) (le_max_left _ _) hw hL hχ hk hκ hβ hs
    hq'.2 hfree (active_buffer s) hbuf (fun i j => (mul_le_mul_of_nonneg_left (hdiam i j)
      (by norm_num : (0:ℝ) ≤ 20)).trans hsize) hdiam hH pin s T hT ht' hb hc
      hcF hcG sf sg (fun w => (hfg 0 w).1) (fun w => (hgg 0 w).1)
      (fun x w => (hfg x w).2.1) (fun x w => (hgg x w).2.1)).trans
      (add_le_add le_rfl (h₇ hle (ell_le hn hm ht.1) (logScale_pos hH).le s hfree hs M))

end LJ.Exp.Atlas
