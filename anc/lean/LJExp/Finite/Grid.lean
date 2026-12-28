import LJExp.Finite.Exterior
import LJExp.SuperBox

/-!
# A translated square grid

The two coordinates may use the same uniform shift: the union bound on cuts
only needs the two marginals. The integral below also handles pairs lying on
the boundary of the half-open squares.
-/

open MeasureTheory Set Filter

namespace LJ.Exp.Finite

private lemma mean_floor (x : ℝ) :
    IntegrableOn (fun s : ℝ => (⌊x + s⌋ : ℝ)) (Ico 0 1) ∧
    (∫ s in Ico (0 : ℝ) 1, (⌊x + s⌋ : ℝ)) = x := by
  let a := (⌊x⌋ : ℝ) + 1 - x
  have ha : 0 ≤ a := by unfold a; linarith [Int.lt_floor_add_one x]
  have ha' : a ≤ 1 := by unfold a; linarith [Int.floor_le x]
  let f := fun _ : ℝ => (⌊x⌋ : ℝ)
  let g := (Ico a 1).indicator (fun _ : ℝ => (1 : ℝ))
  have hfg : (fun s : ℝ => (⌊x + s⌋ : ℝ)) =ᵐ[volume.restrict (Ico 0 1)] f + g := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    obtain ⟨hs0, hs1⟩ := hs
    simp only [f, g, Pi.add_apply]
    by_cases h : a ≤ s
    · rw [indicator_of_mem (show s ∈ Ico a 1 from ⟨h, hs1⟩)]
      have e : ⌊x + s⌋ = ⌊x⌋ + 1 := by
        rw [Int.floor_eq_iff]; push_cast; unfold a at h
        constructor <;> linarith [Int.lt_floor_add_one x]
      rw [e]; push_cast; rfl
    · rw [indicator_of_notMem (show s ∉ Ico a 1 from fun h' => h h'.1), add_zero]
      have e : ⌊x + s⌋ = ⌊x⌋ := by
        rw [Int.floor_eq_iff]; unfold a at h
        constructor <;> linarith [Int.floor_le x]
      rw [e]
  have hf : IntegrableOn f (Ico 0 1) := integrableOn_const measure_Ico_lt_top.ne
  have hg : IntegrableOn g (Ico 0 1) :=
    (integrableOn_const measure_Ico_lt_top.ne).indicator measurableSet_Ico
  refine ⟨(hf.add hg).congr hfg.symm, ?_⟩
  rw [integral_congr_ae hfg]
  simp only [Pi.add_apply]
  rw [integral_add hf hg]
  unfold f g
  rw [setIntegral_indicator measurableSet_Ico, inter_eq_self_of_subset_right
    (Ico_subset_Ico_left ha), setIntegral_const, setIntegral_const,
    Real.volume_real_Ico_of_le zero_le_one, Real.volume_real_Ico_of_le ha']
  simp only [smul_eq_mul]; unfold a; ring

private lemma cut_coordinate (x y : ℝ) :
    (∫ s in Ico (0 : ℝ) 1, if ⌊x + s⌋ = ⌊y + s⌋ then (0 : ℝ) else 1) ≤ |x - y| := by
  have aux : ∀ x y : ℝ, x ≤ y →
      (∫ s in Ico (0 : ℝ) 1, if ⌊x + s⌋ = ⌊y + s⌋ then (0 : ℝ) else 1) ≤ y - x := by
    intro a b hab
    obtain ⟨ha, ha'⟩ := mean_floor a
    obtain ⟨hb, hb'⟩ := mean_floor b
    refine le_trans ?_ (le_of_eq (show (∫ s in Ico (0 : ℝ) 1,
      ((⌊b + s⌋ : ℝ) - ⌊a + s⌋)) = b - a by rw [integral_sub hb ha, hb', ha']))
    refine integral_mono_of_nonneg (Eventually.of_forall fun s => by dsimp; split <;> norm_num)
      (hb.sub ha) (Eventually.of_forall fun s => ?_)
    have h := Int.floor_mono (add_le_add_left hab s)
    dsimp only
    split
    · rename_i he; simp [he]
    · rename_i he
      have h1 : ⌊a + s⌋ + 1 ≤ ⌊b + s⌋ := by omega
      have h2 : (⌊a + s⌋ : ℝ) + 1 ≤ ⌊b + s⌋ := by exact_mod_cast h1
      linarith
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux x y h
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  simpa only [eq_comm] using aux y x h

noncomputable def grid (u s : ℝ) (x : Plane) : Low.Site :=
  (⌊x 0 / u + s⌋, ⌊x 1 / u + s⌋)

noncomputable def splitCost (u : ℝ) (x y : Plane) (s : ℝ) : ℝ :=
  if grid u s x = grid u s y then 0 else 1

lemma integrable_split (u : ℝ) (x y : Plane) : IntegrableOn (splitCost u x y) (Ico 0 1) := by
  have hg (x : Plane) : Measurable fun s => grid u s x := by unfold grid; fun_prop
  have he : Measurable (splitCost u x y) :=
    Measurable.ite (measurableSet_eq_fun (hg x) (hg y)) measurable_const measurable_const
  refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_Ico_lt_top.ne)
    he.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  unfold splitCost; split <;> simp

theorem split_mean {u : ℝ} (hu : 0 < u) (x y : Plane) :
    (∫ s in Ico (0 : ℝ) 1, splitCost u x y s) ≤ min 1 (2 * ‖x - y‖ / u) := by
  let F := fun (i : Fin 2) (s : ℝ) =>
    if ⌊x i / u + s⌋ = ⌊y i / u + s⌋ then (0 : ℝ) else 1
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ico 0 1) := integrableOn_const measure_Ico_lt_top.ne
  have hi (i) : IntegrableOn (F i) (Ico 0 1) := by
    have hm : Measurable (F i) := by
      unfold F
      exact Measurable.ite (measurableSet_eq_fun (by fun_prop) (by fun_prop))
        measurable_const measurable_const
    refine Integrable.mono' hc hm.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    unfold F; split <;> simp
  have hF (i) : ∫ s in Ico (0 : ℝ) 1, F i s ≤ ‖x - y‖ / u := by
    refine (cut_coordinate (x i / u) (y i / u)).trans ?_
    rw [← sub_div, abs_div, abs_of_pos hu]
    have h := PiLp.norm_apply_le (x - y) i
    rw [Real.norm_eq_abs, PiLp.sub_apply] at h
    exact div_le_div_of_nonneg_right h hu.le
  refine le_min ((integral_mono (integrable_split _ _ _) hc fun s => ?_).trans ?_) ?_
  · unfold splitCost; split <;> simp
  · rw [setIntegral_const, Real.volume_real_Ico_of_le zero_le_one]; simp
  refine (integral_mono (integrable_split _ _ _) ((hi 0).add (hi 1)) (fun s => ?_)).trans ?_
  · simp only [splitCost, grid, F, Pi.add_apply, Prod.mk.injEq]
    split_ifs <;> norm_num
    tauto
  · simp only [Pi.add_apply]
    rw [integral_add (hi 0) (hi 1)]
    exact (add_le_add (hF 0) (hF 1)).trans (le_of_eq (by ring))

end LJ.Exp.Finite
