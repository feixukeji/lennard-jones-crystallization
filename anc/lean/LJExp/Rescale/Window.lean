import LJExp.Rescale.Static
import LJExp.WindowEnergy

/-! # A window bound with a constant independent of the compression -/

open MeasureTheory Set Filter
open scoped ENNReal
namespace LJ.Exp.Rescale
open LJ LJ.Low LJ.Local LJ.LowStatement

variable {m n ℓ R ε L D t : ℝ}

private lemma bad_index (ha : 0 < Gen.spacing m n) (hℓ : 0 < ℓ)
    (hR : 0 < R) (hℓa : ℓ ≤ Gen.spacing m n) {S : Config} {x : Plane}
    (hx : x ∈ innerSq 0 L (R + 1)) (hbad : DefectAt m n ℓ R ε S x)
    {i} (hi : ptsL L S i = x) :
    ¬ Gen.Regular (Gen.spacing m n) R (min ε (Gen.spacing m n / 4))
      ((Gen.spacing m n / ℓ) • ptsL L S) i := by
  have hd : R * ℓ / Gen.spacing m n < R + 1 := by
    rw [div_lt_iff₀ ha]
    linarith [mul_le_mul_of_nonneg_left hℓa hR.le]
  obtain ⟨hxin, hno⟩ := defect_inner ha hℓ hR hd hx hbad
  rintro ⟨Q, π, hfit, hcover⟩
  let T := S.inn (Local.square 0 L)
  let f := fun j => (⟨ptsL L S j, by rw [show T.1 = _ from S.inn_carrier]; exact ptsL_mem L S j⟩ : T.1)
  apply hno
  refine ⟨Q, f ∘ π, fun p hp => ?_, fun y hy => ?_⟩
  · specialize hfit p hp
    simp only [Pi.smul_apply, hi, min_assoc, min_self] at hfit
    exact hfit
  · have hy' : y.1 ∈ S.1 ∩ Local.square 0 L := by
      rw [← S.inn_carrier]; exact y.2
    obtain ⟨j, hj⟩ := exists_ptsL hy'.1 hy'.2
    obtain ⟨p, hp, hpj⟩ := hcover j (by simp only [Pi.smul_apply, hi, hj]; exact hy)
    refine ⟨p, hp, Subtype.ext ?_⟩
    change ptsL L S (π p) = _
    rw [hpj, hj]

lemma window_count (ha : 0 < Gen.spacing m n) (hℓ : 0 < ℓ) (hR : 0 < R)
    (hℓa : ℓ ≤ Gen.spacing m n) (L : ℝ) (S : Config) :
    (defectCount m n ℓ R ε (innerSq 0 L (R+1)) S).toReal ≤
      Gen.nDefective (Gen.spacing m n) R (min ε (Gen.spacing m n / 4))
        ((Gen.spacing m n / ℓ) • ptsL L S) := by
  obtain ⟨Z, hZ, h⟩ := Static.count_on_set (ε := ε) ha hℓ hR S
    (measurableSet_innerSq 0 L (R+1)) (innerSq_subset (by positivity))
  have hex (x : Z) : ∃ i, ptsL L S i = x.1 :=
    exists_ptsL (h x.1 x.2).2.choose (innerSq_subset (by positivity) (h x.1 x.2).1)
  choose f hf using hex
  let A := {i // ¬ Gen.Regular (Gen.spacing m n) R (min ε (Gen.spacing m n / 4))
    ((Gen.spacing m n / ℓ) • ptsL L S) i}
  let g : Z → A := fun x => ⟨f x, bad_index ha hℓ hR hℓa
    (h x.1 x.2).1 (h x.1 x.2).2 (hf x)⟩
  have hi : Function.Injective g := by
    intro x y he
    have he' : f x = f y := congrArg Subtype.val he
    exact Subtype.ext ((hf x).symm.trans (he' ▸ hf y))
  rw [← hZ, Gen.nDefective]
  have h1 := Nat.card_le_card_of_injective g hi
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h1
  exact Nat.cast_le.mpr h1

/-- A single test constant works for all compressions `t>1`. Only the size
from which the square estimate holds can depend on `t` and the area error. -/
theorem window_uniform (hn : 2 < n) (hm : n < m) (hR : 0 < R)
    (hD : 0 < D) (hV : ∀ z : Plane, -(D * Low.dcy n z) ≤ Gen.V m n ‖z‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 1 < t → ∀ η : ℝ, 0 < η → ∀ᶠ L : ℝ in atTop,
      ∀ S : Config, GB.attr D n L S ≠ ⊤ →
      (defectCount m n (ell m n t) R ε (innerSq 0 L (R + 1)) S).toReal ≤
        C * (min ε (Gen.spacing m n / 4) ^ 2)⁻¹ *
          (rootedEnergy m n L S - muT m n t * (S.meas (Local.square 0 L)).toReal +
          (pT m n t + η) * L ^ 2 + (GB.attr D n L S).toReal / 2) := by
  have ha := Gen.spacing_pos hn hm
  obtain ⟨K, hK, h⟩ := Gen.localOrder m n hn hm
  refine ⟨K * max R (Gen.spacing m n) ^ 6 * 2, by positivity, fun ε hε t ht η hη => ?_⟩
  let e := min ε (Gen.spacing m n / 4)
  have he : 0 < e := lt_min hε (by positivity)
  let C := K * max R (Gen.spacing m n) ^ 6 * (e ^ 2)⁻¹
  have hC : 0 < C := by unfold C; positivity
  have hℓ := ell_pos hn hm (zero_lt_one.trans ht)
  filter_upwards [compressed_excess hn hm ht hη] with L hL S hs
  have hx := ptsL_injective L S
  have hi : Function.Injective ((Gen.spacing m n / ell m n t) • ptsL L S) :=
    (smul_right_injective Plane (div_pos ha hℓ).ne').comp hx
  have h1 := h R e hR he (min_le_right _ _) _ _ hi
  have h2 := window_count (ε := ε) ha hℓ hR (ell_le hn hm ht.le) L S
  have h3 := hL _ hx (fun i j => by
    have h4 := (ptsL_mem L S i).2 j
    simp only [PiLp.zero_apply, zero_add] at h4
    exact ⟨h4.1, h4.2.le⟩)
  have h4 := Static.energy_le hn hm S hD hV hs
  rw [EF_im hn hm hx] at h4
  rw [← card_ptsL, ENNReal.toReal_natCast, mul_right_comm _ (2 : ℝ), mul_assoc C]
  refine (h2.trans h1).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact h3.trans (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))

end LJ.Exp.Rescale
