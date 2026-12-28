import LJExp.Static
import LJExp.Subgrad.Main

/-! # The static estimate in a square cut out of an infinite configuration -/

open MeasureTheory Set Filter
open scoped ENNReal
namespace LJ.Exp.Static
open LJ LJ.Low LJ.Local LJ.LowStatement

variable {m n ℓ R ε L D t : ℝ}

lemma window_eq (S : Config) (L : ℝ) :
    (im (ptsL L S) : Set Plane) = S.1 ∩ Local.square 0 L := by
  ext p
  rw [Finset.mem_coe, mem_im]
  exact ⟨by rintro ⟨i, rfl⟩; exact ptsL_mem L S i, fun h => exists_ptsL h.1 h.2⟩

lemma energy_le (hn : 2 < n) (hm : n < m) (S : Config)
    (hD : 0 < D) (hV : ∀ z : Plane, -(D * Low.dcy n z) ≤ Gen.V m n ‖z‖)
    (hA : GB.attr D n L S ≠ ⊤) :
    EF m n (im (ptsL L S)) ≤ rootedEnergy m n L S + (GB.attr D n L S).toReal / 2 := by
  let ξ := S.out (Local.square 0 L)
  have hx (i) := (ptsL_mem L S i).2
  have hi := ptsL_injective L S
  have he : ξ.add (ptsL L S) = S := by
    apply Config.ext'
    change range (ptsL L S) ∪ S.1 \ Local.square 0 L = S.1
    ext y
    constructor
    · rintro (⟨i, rfl⟩ | h)
      · exact (ptsL_mem L S i).1
      · exact h.1
    · intro h
      by_cases hy : y ∈ Local.square 0 L
      · exact Or.inl (exists_ptsL h hy)
      · exact Or.inr ⟨h, hy⟩
  have he' : GB.attr D n L S = ∑ i, GB.nbr D n ξ (ptsL L S i) := by
    have h := GB.attr_add D n S hi hx
    rw [show (S.out (Local.square 0 L)).add (ptsL L S) = S from he] at h
    exact h
  rw [he'] at hA
  have hb := Subgrad.rootedEnergy_add hn hm S hi hx fun i =>
    Subgrad.nb_ne_top_of_nbr hD (ENNReal.sum_ne_top.mp hA i (Finset.mem_univ _))
  rw [show (S.out (Local.square 0 L)).add (ptsL L S) = S from he] at hb
  have ho := GB.outer_ge hV hD hA
  rw [EF_im hn hm hi, he', hb]
  unfold ξ at *
  linarith

lemma count_on_set (ha : 0 < Gen.spacing m n) (hℓ : 0 < ℓ) (hR : 0 < R)
    (S : Config) {D : Set Plane} (hD : MeasurableSet D) (hd : D ⊆ Local.square 0 L) :
    ∃ Z : Finset Plane, (Z.card : ℝ) = (defectCount m n ℓ R ε D S).toReal ∧
      ∀ x ∈ Z, x ∈ D ∧ DefectAt m n ℓ R ε S x := by
  let A := D ∩ {x | DefectAt m n ℓ R ε S x}
  have hA : MeasurableSet A := hD.inter (measurable_prodMk_left (measurableSet_defectAt ha hℓ hR))
  have hf : (A ∩ S.1).Finite := by
    refine (S.2 (2 * L)).subset fun x hx => ⟨hx.2, ?_⟩
    exact square_subset_ball_zero L (hd hx.1.1)
  refine ⟨hf.toFinset, ?_, fun x hx => (hf.mem_toFinset.mp hx).1⟩
  change _ = (S.meas A).toReal
  conv_rhs => rw [S.meas_apply hA, ← hf.coe_toFinset, Measure.count_apply_finset,
    ENNReal.toReal_natCast]

private lemma not_good (ha : 0 < Gen.spacing m n) {S : Config} {x : Plane}
    {X : Finset Plane} (hX : S.1 = (X : Set Plane)) (hx : x ∈ X)
    (h : DefectAt m n ℓ R ε S x) :
    ¬ Good (aLJ / Gen.spacing m n * R) (aLJ / Gen.spacing m n * ε)
      (fun y : X => (aLJ / ℓ) • (y : Plane)) ⟨x, hx⟩ := by
  let T : Config := ⟨X, fun _ => X.finite_toSet.subset inter_subset_left⟩
  have he : S = T := Config.ext' hX
  rw [he] at h
  exact mt (good_iff_GT T (x := x) hx).mp ((defect_iff ha).mp h).2

/-- The margin and static constant are independent of the Gibbs parameters
and of the error per unit area in the large square. -/
theorem window (hn : 2 < n) (hm : n < m) (ht : 1 ≤ t)
    (hR : 0 < R) (hε : 0 < ε) (hD : 0 < D)
    (hV : ∀ z : Plane, -(D * Low.dcy n z) ≤ Gen.V m n ‖z‖) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ η : ℝ, 0 < η → ∀ᶠ L : ℝ in atTop,
      ∀ S : Config, GB.attr D n L S ≠ ⊤ →
      (defectCount m n (ell m n t) R ε (innerSq 0 L d) S).toReal ≤
        C * (rootedEnergy m n L S - muT m n t * (S.meas (Local.square 0 L)).toReal +
          (pT m n t + η) * L ^ 2 + (GB.attr D n L S).toReal / 2) := by
  have ha := Gen.spacing_pos hn hm
  have ha' := aLJ_pos
  have hℓ := ell_pos hn hm (show 0 < t by linarith)
  obtain ⟨A, c₀, hc₀, hA⟩ := square_energy hn hm ht
  obtain ⟨d₀, C, hd₀, hC, h⟩ := interior A hℓ hc₀
    (R := aLJ / Gen.spacing m n * R) (ε := aLJ / Gen.spacing m n * ε)
    (by positivity) (by positivity)
  let d := d₀ + R * ell m n t / Gen.spacing m n
  have hd : 0 < d := by unfold d; positivity
  have hd' : d₀ < d := lt_add_of_pos_right _ (by positivity)
  refine ⟨d, C, hd, hC, fun η hη => ?_⟩
  filter_upwards [hA η hη] with L hL S hs
  let X := im (ptsL L S)
  have hX : (X : Set Plane) = S.1 ∩ Local.square 0 L := window_eq S L
  have hsub : Local.square 0 L ⊆ squareBox L := fun x hx i => by
    have hi := hx i
    simp only [PiLp.zero_apply, zero_add] at hi
    exact ⟨hi.1, hi.2.le⟩
  have hXD : (X : Set Plane) ⊆ squareBox L := by rw [hX]; exact inter_subset_right.trans hsub
  obtain ⟨δ, h1, h2⟩ := hL
  obtain ⟨Y, hY, hcfg⟩ := h1 X hXD
  obtain ⟨Z, hZ, hmem⟩ := count_on_set (ε := ε) ha hℓ hR S
    (measurableSet_innerSq 0 L d) (innerSq_subset hd.le)
  have hZX : Z ⊆ X := by
    intro x hx
    rw [← Finset.mem_coe, hX]
    obtain ⟨hi, hbad⟩ := hmem x hx
    exact ⟨hbad.choose, innerSq_subset hd.le hi⟩
  have hnear (x) (hx : x ∈ Z) (z : Plane) (hz : ‖z - x‖ ≤ d₀) : z ∈ Y ↔ z ∈ X := by
    have hzin : z ∈ Local.square 0 L := by
      by_contra hout
      have h3 := le_norm_of_inner (hmem x hx).1 hout
      rw [norm_sub_rev] at h3
      linarith
    rw [← Finset.mem_coe, ← hY, mem_inter_iff, and_iff_left (hsub hzin)]
  have hab : (X : Set Plane) ⊆ Y := by rw [← hY]; exact inter_subset_left
  have hcnt := h X Z Y (δ X) hab hcfg hZX hnear fun x hx hx' =>
    not_good ha ((S.inn_carrier (Λ := Local.square 0 L)).trans hX.symm) hx'
      (defect_inner ha hℓ hR (show R * ell m n t / Gen.spacing m n < d by unfold d; linarith)
        (hmem x hx).1 (hmem x hx).2)
  rw [hZ] at hcnt
  refine hcnt.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  have hc : (X.card : ℝ) = (S.meas (Local.square 0 L)).toReal := by
    rw [← card_ptsL, ENNReal.toReal_natCast]
    unfold X
    rw [card_im (ptsL_injective L S), Fintype.card_fin]
  have h3 := h2 X hXD
  rw [hc] at h3
  have h4 : EF m n X ≤ _ := energy_le hn hm S hD hV hs
  linarith

end LJ.Exp.Static
