import LJExp.Labels.Train

/-! # The squared-length strain of the labelled mean

At each passing site take the maximum of the six radial and six rim
errors, divided by the squared spacing. Take zero at a failing site.
-/

open MeasureTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels
open LJ LJ.Local

variable {ι : Type} [Fintype ι] {K : ι → Prop} {q δ : ℝ} {x : ι → Plane} {i : ι}

def tests (q : ℝ) (x : ι → Plane) (i : ι) :=
  Finset.univ.filter (fun p : (Fin 6 → ι) × Fin 6 => Local.HexAt q x i p.1)

def error (x : ι → Plane) (i : ι) (p : (Fin 6 → ι) × Fin 6) : ℝ :=
  max |‖x (p.1 p.2)-x i‖^2-aLJ^2| |‖x (p.1 (p.2+1))-x (p.1 p.2)‖^2-aLJ^2| / aLJ^2

def deviation (q : ℝ) (x : ι → Plane) (i : ι) : ℝ :=
  if h : (tests q x i).Nonempty then (tests q x i).sup' h (error x i) else 0

def strain (q : ℝ) (x : ι → Plane) := ∑ i, deviation q x i ^ 2

lemma strain_nonneg (q : ℝ) (x : ι → Plane) : 0 ≤ strain q x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma deviation_bad (h : ¬ Hexagonal q x i) : deviation q x i = 0 := by
  rw [deviation,dite_eq_right]
  exact fun ⟨p,hp⟩ => h ⟨p.1,(Finset.mem_filter.mp hp).2⟩

lemma deviation_spec {ν : Fin 6 → ι} (h : Local.HexAt q x i ν) :
    deviation q x i ≤ q ∧ Local.HexAt (deviation q x i) x i ν := by
  have hm (k) : (ν,k) ∈ tests q x i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  have hn : (tests q x i).Nonempty := ⟨_,hm 0⟩
  have ha := pow_pos aLJ_pos 2
  have he (k) := (div_le_iff₀ ha).mp (show error x i (ν,k) ≤ deviation q x i by
    rw [deviation,dite_eq_left hn]; exact Finset.le_sup' (error x i) (hm k))
  refine ⟨?_,h.ne,h.cover,fun k => (max_le_iff.mp (he k)).1,
    fun k => (max_le_iff.mp (he k)).2,h.ccw⟩
  rw [deviation,dite_eq_left hn,Finset.sup'_le_iff]
  intro p hp
  have hh := (Finset.mem_filter.mp hp).2
  exact (div_le_iff₀ ha).mpr (max_le (hh.len _) (hh.side _))

lemma residual_strain {g : Mesh K} (hq : q ≤ 1/50) (hx : Fits K g.f q x) :
    ‖residual g x‖^2 ≤ 9 * aLJ^2 * strain q x := by
  rw [residual_sq,Fintype.sum_prod_type,strain,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h (k : Fin 6) : ‖residual g x (i,k)‖^2 ≤ (6/5 * deviation q x i * aLJ)^2 := by
    rw [residual_apply]
    split
    · rename_i hi
      obtain ⟨hle,he⟩ := deviation_spec (hx i hi)
      exact pow_le_pow_left₀ (norm_nonneg _) (he.step (hle.trans hq) k) 2
    · rw [norm_zero,zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg _
  refine (Finset.sum_le_sum (s := Finset.univ) (fun k _ => h k)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  linarith [mul_nonneg (sq_nonneg aLJ) (sq_nonneg (deviation q x i))]

def threshold (ε : ℝ) := ε * aLJ / 80
lemma threshold_pos {ε : ℝ} (he : 0 < ε) : 0 < threshold ε := by
  unfold threshold; have := aLJ_pos; positivity

theorem mean_cost {g : Mesh K} {w : Script K} {ε : ℝ} (he : 0 < ε)
    {P : Measure (ι → Plane)} [IsProbabilityMeasure P] (hi : Integrable id P)
    (hr : ∀ᵐ x ∂P, Run g (threshold ε) w x) (hq : q ≤ 1/50)
    (hy : Fits K g.f q (∫ x, x ∂P)) :
    (w.length : ℝ) ≤ 14400 / ε^2 * strain q (∫ x, x ∂P) := by
  have h1 := (trace_cost (threshold_pos he) (trace_mean hi (hr.mono fun _ hx => hx.1))).trans
    (residual_strain hq hy)
  unfold threshold at h1
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos aLJ_pos 2)
  linarith

end LJ.Exp.Labels
