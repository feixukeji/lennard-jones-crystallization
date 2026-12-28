import LJExp.Trial.Labels

/-! # Free and periodic bond sums on one block

Express the interaction energy of a moved configuration with free boundaries
as a sum over lattice offsets. The two bond lists agree for offsets inside
the cutoff that do not cross a seam.
-/

open Set Filter Topology
open scoped Classical
noncomputable section
namespace LJ.Exp.Trial
open LJ LJ.Low Vibration Transport

variable {M : ℕ} [NeZero M] {m n β ℓ : ℝ}

def stays (v : NZ) (i : Tor M) : Prop :=
  site (i + offset M v.1) - site i = v.1

private lemma val_shift (j : ZMod M) (t : ℤ) (h : inside j t) :
    ((j + (t : ZMod M)).val : ℤ) = j.val + t := by
  let q := ((j.val : ℤ) + t).toNat
  have he : (q : ℤ) = (j.val : ℤ) + t := Int.toNat_of_nonneg h.1
  have hq : q < M := by exact_mod_cast (show (q : ℤ) < M by rw [he]; exact h.2)
  have e : (q : ZMod M) = (j.val : ZMod M) + (t : ZMod M) := by
    exact_mod_cast congrArg (fun a : ℤ => (a : ZMod M)) he
  rw [ZMod.natCast_zmod_val] at e
  rw [← e, ZMod.val_natCast_of_lt hq, he]

lemma stays_of_good {v : NZ} {i : Tor M} (h : good v i) : stays v i := by
  rw [stays, sub_eq_iff_eq_add, add_comm v.1]
  exact Prod.ext (val_shift _ _ h.2.1) (val_shift _ _ h.2.2)

def bond (m n β ℓ : ℝ) (u : Tor M → Plane) (v : NZ) (i : Tor M) :=
  Gen.V m n ‖triPoint ℓ v.1 + (√β)⁻¹ • diff u v.1 i‖

def base (m n ℓ : ℝ) (v : NZ) := Gen.V m n ‖triPoint ℓ v.1‖

private lemma row_sum (hn : 2 < n) (hm : n < m) (β ℓ : ℝ) (u : Tor M → Plane) (i : Tor M) :
    ∀ᶠ s : Finset NZ in atTop,
      ∑ j, Gen.V m n ‖move β ℓ u i - move β ℓ u j‖ =
        ∑ v ∈ s, if stays v i then bond m n β ℓ u v i else 0 := by
  let T := Finset.univ.erase i
  have hj (j) (h : j ∈ T) : site j - site i ≠ 0 :=
    sub_ne_zero.mpr (site_injective.ne (Finset.mem_erase.mp h).1)
  let f := fun j h => (⟨site j - site i, hj j h⟩ : NZ)
  filter_upwards [eventually_ge_atTop (T.attach.image (fun j => f j.1 j.2))] with s hs
  rw [← Finset.sum_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self,
    Low.V_zero hn hm, zero_add]
  refine Finset.sum_bij f ?_ ?_ ?_ ?_
  · intro j h
    refine Finset.mem_filter.mpr ⟨hs (Finset.mem_image.mpr
      ⟨⟨j,h⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
    simp only [stays, f, shift_site]
  · intro j h k h' e
    exact site_injective (sub_left_inj.mp (congrArg Subtype.val e))
  · intro v hv
    have h := (Finset.mem_filter.mp hv).2
    have hne : i + offset M v.1 ≠ i := by
      intro e
      exact v.2 (by rw [← h, e, sub_self])
    exact ⟨_, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, Subtype.ext h⟩
  · intro j _
    rw [norm_sub_rev, move_sub]
    rfl

def openSum (m n β ℓ : ℝ) (u : Tor M → Plane) (v : NZ) :=
  ∑ i, if stays v i then bond m n β ℓ u v i else 0

def perSum (m n β ℓ : ℝ) (u : Tor M → Plane) (v : NZ) :=
  ∑ i : Tor M, if v ∈ cut M then bond m n β ℓ u v i else base m n ℓ v

lemma open_eventually (hn : 2 < n) (hm : n < m) (β ℓ : ℝ) (u : Tor M → Plane) :
    ∀ᶠ s : Finset NZ in atTop,
      HF m n (move β ℓ u) = 1 / 2 * ∑ v ∈ s, openSum m n β ℓ u v := by
  filter_upwards [eventually_all.mpr (row_sum hn hm β ℓ u)] with s hs
  unfold HF openSum
  rw [Finset.sum_comm (s := s)]
  exact congrArg ((1/2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ => hs i)

lemma per_tendsto (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (β : ℝ) (u : Tor M → Plane) :
    Tendsto (fun s : Finset NZ => 1 / 2 * ∑ v ∈ s, perSum m n β ℓ u v) atTop
      (𝓝 ((M : ℝ) ^ 2 * Gen.latEnergy m n ℓ + deltaE m n β ℓ u)) := by
  have hs : Summable (base m n ℓ) := by
    refine ((summable_V hn hm hl 0).subtype (· ≠ 0)).congr fun v => ?_
    simp only [Function.comp_apply, zero_sub, norm_neg, base]
  let F := fun v => ∑ i, (bond m n β ℓ u v i - base m n ℓ v)
  have e (v) : perSum m n β ℓ u v = (M : ℝ) ^ 2 * base m n ℓ v +
      (if v ∈ cut M then F v else 0) := by
    by_cases hv : v ∈ cut M <;>
      simp only [perSum, hv, ite_true, ite_false, F, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, card_tor, Nat.cast_pow] <;> ring
  have h := ((hs.hasSum.const_mul (1/2)).const_mul ((M : ℝ) ^ 2)).add
    (tendsto_const_nhds (x := deltaE m n β ℓ u))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (cut M)] with s hs'
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  rw [show s.filter (· ∈ cut M) = cut M by
    ext v; rw [Finset.mem_filter, and_iff_right_of_imp (fun hv => hs' hv)]]
  change (M : ℝ) ^ 2 * (1/2 * ∑ v ∈ s, base m n ℓ v) + 1/2 * ∑ v ∈ cut M, F v = _
  ring

end LJ.Exp.Trial
