import LJExp.Labels.Main
import LJExp.Comparison.Static
import LJExp.Finite.BondOrder

/-!
# Charging the twelve-error strain to the static excess

Each good centre supplies a radial or a rim bond realising its largest
error. A bond may be used at several centres. They are separated and
are contained in a single disc, giving a uniform multiplicity bound.
-/

open Set
open scoped Classical
noncomputable section
namespace LJ.Exp.Comparison
open LJ LJ.Local LJ.Low Labels

variable {N : ℕ} {m n a q c δ c₀ t L : ℝ} {x : Fin N → Plane}

private lemma witness (ha : 0 < a) (hq : q ≤ 1/50) {i : Fin N}
    (h : Hexagonal q (Gen.resc a x) i) :
    ∃ p : Plane × Plane, Finite.centralPair (range x) (range x) p ∧
      ‖x i - p.1‖ ≤ 2*a ∧
      deviation q (Gen.resc a x) i = |‖p.1-p.2‖^2 / a^2 - 1| := by
  obtain ⟨ν,hν⟩ := h
  have he := twelve_errors ha hq hν
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k : Fin 6 => max |‖x (ν k)-x i‖^2/a^2-1|
      |‖x (ν (k+1))-x (ν k)‖^2/a^2-1|)
  rw [hk] at he
  have hd : ‖x i - x (ν k)‖ ≤ 2*a := by
    rw [norm_sub_rev]
    have h₁ := (radius_iff (x := x) (i := i) (j := ν k) ha).mp
      ((hν.norm_le hq k).trans (by linarith [aLJ_pos]))
    linarith
  have h₀ := (deviation_spec hν).1.trans hq
  rw [he] at h₀
  rcases le_total |‖x (ν k)-x i‖^2/a^2-1| |‖x (ν (k+1))-x (ν k)‖^2/a^2-1| with h | h
  · rw [max_eq_right h] at he
    refine ⟨(x (ν k), x (ν (k+1))), ⟨mem_range_self _, mem_range_self _, ?_⟩, hd, ?_⟩
    · intro hn
      change x (ν k) = x (ν (k+1)) at hn
      have h₁ := (max_le_iff.mp h₀).2
      simp [hn] at h₁
      norm_num at h₁
    · rw [he, norm_sub_rev]
  · rw [max_eq_left h] at he
    refine ⟨(x (ν k), x i), ⟨mem_range_self _, mem_range_self _, ?_⟩, hd, he⟩
    intro hn
    change x (ν k) = x i at hn
    have h₁ := (max_le_iff.mp h₀).1
    simp [hn] at h₁
    norm_num at h₁

private lemma multiplicity (ha : 0 < a) (hq : q ≤ 1/50) (T : Finset (Fin N))
    (hg : ∀ i ∈ T, Hexagonal q (Gen.resc a x) i)
    (z : Plane) (hz : ∀ i ∈ T, ‖x i - z‖ ≤ 2*a) : (T.card : ℝ) ≤ 81 := by
  have hs (i) (hi : i ∈ T) (j) (_ : j ∈ T) (hne : i ≠ j) :
      a / 2 ≤ ‖x i - x j‖ := by
    obtain ⟨ν,hν⟩ := hg i hi
    by_contra! h
    have h₁ := hν.cover j hne.symm ((radius_iff ha).mpr (by rw [norm_sub_rev]; linarith))
    obtain ⟨k,rfl⟩ := h₁
    have h₂ := (abs_le.mp (error_iff (x := x) (i := i) (j := ν k) ha |>.mp (hν.len k))).1
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity), norm_sub_rev] at h₂
    nlinarith [norm_nonneg (x i - x (ν k))]
  refine (card_le_disc (half_pos ha) (by positivity) T x hs z hz).trans_eq ?_
  rw [show 2 * (2*a) / (a/2) = 8 by field_simp; ring]
  norm_num

theorem strain_charge {P : SPair m n a} (ha : 0 < a) (hq : q ≤ 1/50)
    (hc : 0 < c) (hquad : ∀ z : Plane, |‖z‖^2/a^2 - 1| ≤ 1/50 →
      c * (‖z‖^2/a^2 - 1)^2 ≤ P.w z)
    (hcfg : IsCfg P c₀ (range x) δ) :
    c * strain q (Gen.resc a x) ≤ 162 * δ := by
  let y := Gen.resc a x
  let T := Finset.univ.filter (Hexagonal q y)
  have hg (i : T) : Hexagonal q y i.1 := (Finset.mem_filter.mp i.2).2
  choose f hp hd he using fun i : T => witness ha hq (hg i)
  let S := Finset.univ.image f
  have hS : ∀ p ∈ S, Finite.centralPair (range x) (range x) p := by
    intro p h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact hp i
  have hgap (i : T) : c * deviation q y i.1 ^ 2 ≤ P.w ((f i).1 - (f i).2) := by
    obtain ⟨_,hν⟩ := hg i
    have h := (deviation_spec hν).1.trans hq
    unfold y at h ⊢
    rw [he i] at h ⊢
    rw [sq_abs]
    exact hquad _ h
  have hcard (p : Plane × Plane) :
      ((Finset.univ.filter fun i : T => f i = p).card : ℝ) ≤ 81 := by
    let J := Finset.univ.filter fun i : T => f i = p
    have h₁ : ∀ i ∈ J.image Subtype.val, Hexagonal q (Gen.resc a x) i := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact hg j
    have h₂ := multiplicity ha hq _ h₁ p.1 fun i hi => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      rw [← (Finset.mem_filter.mp hj).2]; exact hd j
    rwa [Finset.card_image_of_injective _ Subtype.val_injective] at h₂
  have eq : strain q y = ∑ i : T, deviation q y i.1 ^ 2 := by
    rw [Finset.sum_coe_sort T (fun i => deviation q y i ^ 2)]
    unfold T
    rw [Finset.sum_filter_of_ne (by
      intro i _ h
      by_contra hh
      simp [deviation_bad hh] at h)]
    rfl
  change c * strain q y ≤ _
  rw [eq, Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => hgap i)).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (t := S) (g := f)
    (fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ i))]
  have h₁ := mul_le_mul_of_nonneg_left (Finite.cfg_pairs hcfg S hS)
    (show (0 : ℝ) ≤ 81 by norm_num)
  rw [Finset.mul_sum] at h₁
  refine le_trans ?_ (h₁.trans_eq (by ring))
  refine Finset.sum_le_sum fun p h => ?_
  rw [Finset.sum_congr rfl (g := fun _ => P.w (p.1 - p.2))
    (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const, nsmul_eq_mul]
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact mul_le_mul_of_nonneg_right (hcard _)
    ((mul_nonneg hc.le (sq_nonneg _)).trans (hgap i))

theorem strain_free (hn : 2 < n) (hm : n < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {x : Fin N → Plane}, Function.Injective x →
      ∀ q : ℝ, q ≤ 1/50 → strain q (Gen.resc (Gen.spacing m n) x) ≤ C * Gen.excess m n x := by
  have ha := Gen.spacing_pos hn hm
  obtain ⟨P, hP, -⟩ := exists_good hn hm ha le_rfl
  obtain ⟨_, _, hfree⟩ := isCfg_free hn hm P (hP rfl)
  obtain ⟨c, hc, hquad⟩ := P.quad
  refine ⟨162/c, by positivity, ?_⟩
  intro N x hi q hq
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
  exact strain_charge ha hq hc hquad (hfree _ x hi)

end LJ.Exp.Comparison
