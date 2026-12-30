import LJExp.Deformation.Gap.Local

/-! # A physical gap without a global lattice chart

Compactness in the density parameter gives a common gap, radius and star
tolerance for the physical harmonic form. The massive torus is not used
in this last comparison: the displacement error is bounded directly by
the physical short-edge sum.
-/

open Filter Set
noncomputable section
namespace LJ.Exp.Deformation
open LJ Vibration
variable {m n tp : ℝ} {χ : ℝ → ℝ}

namespace Gap

theorem uniform_harmonic (hn : 2 < n) (hm : n < m) (tp : ℝ) :
    ∃ c R q : ℝ, 0 < c ∧ 4 ≤ R ∧ 0 < q ∧ q ≤ 1/50 ∧
      ∀ t ∈ Icc 1 tp, ∀ {N : ℕ} (Y : Fin N → Plane) (K : Fin N → Prop),
        let y := Gen.resc (ell m n t) Y
        (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) → clean K y q R →
        ∀ u, Labels.Locked K u → c * shortSq y u ≤ harmonic m n Y u := by
  let P := fun S : Set ℝ => ∃ c R q : ℝ, 0 < c ∧ 4 ≤ R ∧ 0 < q ∧ q ≤ 1/50 ∧
      ∀ t ∈ S, ∀ {N : ℕ} (Y : Fin N → Plane) (K : Fin N → Prop),
        let y := Gen.resc (ell m n t) Y
        (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) → clean K y q R →
        ∀ u, Labels.Locked K u → c * shortSq y u ≤ harmonic m n Y u
  refine isCompact_Icc.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨1,4,1/50,one_pos,le_rfl,by norm_num,le_rfl,fun _ h => False.elim h⟩
  · rintro S T hst ⟨c,R,q,hc,hR,hq,hq',h⟩
    exact ⟨c,R,q,hc,hR,hq,hq',fun t ht => h t (hst ht)⟩
  · rintro S T ⟨c,R,q,hc,hR,hq,hq',h⟩ ⟨d,L,p,hd,-,hp,-,g⟩
    refine ⟨min c d,max R L,min q p,lt_min hc hd,hR.trans (le_max_left _ _),
      lt_min hq hp,(min_le_left _ _).trans hq',?_⟩
    intro t ht N Y K y hs hclean u hu
    rcases ht with ht|ht
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (shortSq_nn _ _)).trans
        (h t ht Y K hs (hclean.mono (min_le_left _ _) (le_max_left _ _)) u hu)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (shortSq_nn _ _)).trans
        (g t ht Y K hs (hclean.mono (min_le_right _ _) (le_max_right _ _)) u hu)
  · intro t ht
    have ht' := one_pos.trans_le ht.1
    obtain ⟨c,R,q,hc,hR,hq,hq',h⟩ :=
      local_harmonic hn hm (ell_pos hn hm ht') (ell_le hn hm ht.1)
    have he := (ell_cont m n ht').eventually h
    exact ⟨_,mem_nhdsWithin_of_mem_nhds he,c,R,q,hc,hR,hq,hq',fun _ hs => hs⟩

end Gap

theorem physical_gap (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ c : ℝ, 0 < κ₀ ∧ 0 < c ∧ ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∃ R q : ℝ, 4 ≤ R ∧ 0 < q ∧ q ≤ 1/50 ∧
      ∀ {β t : ℝ}, 0 < β → t ∈ Icc 1 tp →
      ∀ {N : ℕ} (Y : Fin N → Plane) (K : Fin N → Prop),
        let y := Gen.resc (ell m n t) Y
        (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) → clean K y q R →
        ∀ u v, Labels.Locked K u → Labels.Locked K v →
        let J := Comparison.vibrationEnergy m n χ κ β Y
        c * shortSq y v ≤ J v ∧ c * shortSq y v ≤ J (u+v) + J (u-v) - 2*J u := by
  obtain ⟨c,R,q,hc,hR,hq,hq',h⟩ := Gap.uniform_harmonic hn hm tp
  have ha := ell_pos hn hm (one_pos.trans htp)
  obtain ⟨k,hk,happrox⟩ := Gap.physical_approx hn hm hχ ha (show 0 < c/8 by positivity)
  refine ⟨k,c/8,hk,by positivity,fun κ hκ hκ' => ⟨R,q,hR,hq,hq',?_⟩⟩
  intro β t hb ht N Y K y hs hclean u v _ hv J
  have hbuf : Buffered K y := hclean.mono hq' (by linarith : 2 ≤ R)
  have hl := ell_lower hn hm (one_pos.trans_le ht.1) ht.2
  have hg := h t ht Y K hs hclean v hv
  obtain ⟨h₁,h₂⟩ := happrox hκ hκ' hb hl Y K hs hbuf u v hv
  dsimp only [J,y]
  constructor <;> linarith only [hg,(abs_le.mp h₁).1,(abs_le.mp h₂).1,
    mul_nonneg hc.le (shortSq_nn y v)]

end LJ.Exp.Deformation
