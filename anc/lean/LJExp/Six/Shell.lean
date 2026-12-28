import LJExp.Six.Average

/-! # Local squared bond errors

On a clean probe the twelve tested bonds lie in the disc of radius `2ℓ`.
The maximum over the near-shell bonds in this disc gives a measurable
tolerance, even when there are no such bonds.
-/

open MeasureTheory Set
noncomputable section
namespace LJ.Exp.Six
open LJ LJ.Local

variable {ℓ q : ℝ} {z x y : Plane} {S : Config}

def err (ℓ : ℝ) (x y : Plane) := |‖x - y‖^2 / ℓ^2 - 1|

def tested (ℓ q : ℝ) (z : Plane) (S : Config) : Set (Plane × Plane) :=
  {p | p.1 ∈ S.1 ∧ p.2 ∈ S.1 ∧ ‖p.1-z‖ ≤ 2*ℓ ∧ ‖p.2-z‖ ≤ 2*ℓ ∧ err ℓ p.1 p.2 ≤ q}

def errors (ℓ q : ℝ) (z : Plane) (S : Config) :=
  insert (0 : ℝ) ((fun p => err ℓ p.1 p.2) '' tested ℓ q z S)

def shell (ℓ q : ℝ) (z : Plane) (S : Config) := sSup (errors ℓ q z S)

lemma shell_spec (ℓ q : ℝ) (z : Plane) (S : Config) : IsGreatest (errors ℓ q z S) (shell ℓ q z S) := by
  have ht : (tested ℓ q z S).Finite := by
    have h0 := S.2 (‖z‖ + 2*ℓ)
    refine (h0.prod h0).subset ?_
    rintro ⟨x,y⟩ ⟨hx,hy,h1,h2,_⟩
    dsimp only at h1 h2
    exact ⟨⟨hx, mem_closedBall_zero_iff.mpr (by linarith [norm_le_norm_add_norm_sub' x z])⟩,
      ⟨hy, mem_closedBall_zero_iff.mpr (by linarith [norm_le_norm_add_norm_sub' y z])⟩⟩
  exact (show (errors ℓ q z S).Nonempty from ⟨0, Or.inl rfl⟩).isGreatest_csSup
    ((ht.image _).insert _)

lemma shell_nn (ℓ q : ℝ) (z : Plane) (S : Config) : 0 ≤ shell ℓ q z S :=
  (shell_spec ℓ q z S).2 (Or.inl rfl)

lemma shell_witness (h : 0 < shell ℓ q z S) :
    ∃ x y : Plane, (x,y) ∈ tested ℓ q z S ∧ err ℓ x y = shell ℓ q z S := by
  rcases (shell_spec ℓ q z S).1 with e | ⟨⟨x,y⟩, hp, he⟩
  · exact absurd e h.ne'
  · exact ⟨x,y,hp,he⟩

lemma shell_le (hq : 0 ≤ q) (ℓ : ℝ) (z : Plane) (S : Config) : shell ℓ q z S ≤ q := by
  rcases (shell_spec ℓ q z S).1 with e | ⟨p,hp,he⟩
  · exact e.le.trans hq
  · exact he.ge.trans hp.2.2.2.2

lemma le_shell (hp : (x,y) ∈ tested ℓ q z S) : err ℓ x y ≤ shell ℓ q z S :=
  (shell_spec _ _ _ _).2 (Or.inr ⟨(x,y),hp,rfl⟩)

lemma shell_clean (hl : 0 < ℓ) (h : Clean ℓ q S z) :
    Clean ℓ (shell ℓ q z S) S z := by
  obtain ⟨x,hx,⟨hm,ν,hi,hr,h1,h2,h3⟩,gap⟩ := h
  have hv (k) : ν k ∈ nbrs ℓ S.1 x := hr ▸ mem_range_self k
  have near (k) : ‖ν k - z‖ ≤ 2*ℓ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (ν k) x z, hx.2.1, (hv k).2.2]
  exact ⟨x, hx, ⟨hm,ν,hi,hr,fun k => le_shell ⟨(hv k).1, hm, near k,
    by change ‖x-z‖ ≤ 2*ℓ; linarith [hx.2.1], h1 k⟩,
    fun k => le_shell ⟨(hv _).1, (hv k).1, near _, near _, h2 k⟩, h3⟩, gap⟩

lemma shell_meas (ℓ q : ℝ) (z : Plane) : Measurable (shell ℓ q z) := by
  apply measurable_of_Ioi
  intro t
  rcases lt_or_ge t 0 with ht | ht
  · have e : shell ℓ q z ⁻¹' Ioi t = univ := eq_univ_of_forall fun S =>
      ht.trans_le (shell_nn _ _ _ S)
    rw [e]; exact MeasurableSet.univ
  have e : shell ℓ q z ⁻¹' Ioi t = {S : Config | ∃ x ∈ S.1, ∃ y ∈ S.1,
      ‖x-z‖ ≤ 2*ℓ ∧ ‖y-z‖ ≤ 2*ℓ ∧ err ℓ x y ≤ q ∧ t < err ℓ x y} := by
    ext S
    constructor
    · intro h
      obtain ⟨x,y,hp,he⟩ := shell_witness (ht.trans_lt (show t < shell ℓ q z S from h))
      exact ⟨x,hp.1,y,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2,he.symm ▸ h⟩
    · rintro ⟨x,hx,y,hy,h1,h2,h3,h4⟩
      exact h4.trans_le (le_shell (x := x) (y := y) ⟨hx,hy,h1,h2,h3⟩)
  rw [e]
  apply exists_pt measurable_id
  apply exists_pt measurable_fst
  have hx : Measurable fun p : (Config × Plane) × Plane => p.1.2 := measurable_snd.comp measurable_fst
  have hy : Measurable fun p : (Config × Plane) × Plane => p.2 := measurable_snd
  have hm : Measurable fun p : (Config × Plane) × Plane => err ℓ p.1.2 p.2 :=
    ((((hx.sub hy).norm.pow_const 2).div_const _).sub_const _).norm
  exact (measurableSet_le (hx.sub_const z).norm measurable_const).inter
    ((measurableSet_le (hy.sub_const z).norm measurable_const).inter
      ((measurableSet_le hm measurable_const).inter (measurableSet_lt measurable_const hm)))

lemma shell_int (hq : 0 ≤ q) (ℓ : ℝ) (z : Plane) (P : Measure Config) [IsFiniteMeasure P] :
    Integrable (fun S => shell ℓ q z S ^ 2) P := by
  refine (integrable_const (q^2)).mono' ((shell_meas ℓ q z).pow_const 2).aestronglyMeasurable ?_
  filter_upwards with S
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (shell_nn _ _ _ _) (shell_le hq _ _ _) _

lemma shell_add_le (ℓ q : ℝ) (z : Plane) (S : Config) (u : Plane) :
    shell ℓ q z S ≤ shell ℓ q (z+u) (S.shift u) := by
  rcases (shell_nn ℓ q z S).eq_or_lt with he | he
  · rw [← he]; exact shell_nn _ _ _ _
  obtain ⟨x,y,hp,h⟩ := shell_witness he
  have he' : err ℓ (x+u) (y+u) = err ℓ x y := by rw [err, err, add_sub_add_right_eq_sub]
  rw [← h, ← he']
  apply le_shell
  refine ⟨S.mem_shift.mpr hp.1, S.mem_shift.mpr hp.2.1, ?_, ?_, he'.le.trans hp.2.2.2.2⟩
  · rw [add_sub_add_right_eq_sub]; exact hp.2.2.1
  · rw [add_sub_add_right_eq_sub]; exact hp.2.2.2.1

lemma shell_mean {P : Measure Config} (hs : Stationary P) (ℓ q : ℝ) (z : Plane) :
    ∫ S, shell ℓ q z S ^ 2 ∂P = ∫ S, shell ℓ q 0 S ^ 2 ∂P := by
  have he := integral_map (μ := P) (Config.measurable_shift' z).aemeasurable
    ((shell_meas ℓ q z).pow_const 2).aestronglyMeasurable
  rw [hs.shift] at he
  rw [he]
  refine integral_congr_ae (Filter.Eventually.of_forall fun S => congrArg (· ^ 2) (le_antisymm ?_ ?_))
  · simpa only [Config.shift_shift, add_neg_cancel, Config.shift_zero] using
      shell_add_le ℓ q z (S.shift z) (-z)
  · simpa only [zero_add] using shell_add_le ℓ q 0 S z

end LJ.Exp.Six
