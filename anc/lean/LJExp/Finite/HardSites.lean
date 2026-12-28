import LJExp.Finite.Exterior

/-!
# A hard-wall reference configuration, uniformly in the density

The compression, the exit bound and the size threshold are independent of
`ρ`. The proof uses the erosion and lattice averaging lemmas of `LJLocal`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Real

namespace LJ.Exp.Finite

open Low (Site)
open Local
open OAI.SharpPlanar (hexNat)

variable {m n a b k ρ : ℝ} {Λ : Set Plane} {N : ℕ}

lemma hard_area (hk : 0 < k) (hρ : 0 < ρ) (hN : 1 ≤ N) (h : HardBox ρ k N Λ) :
    volume Λ ≤ ENNReal.ofReal (k ^ 2 * N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hv : volume Λ ≠ 0 := by rw [h.area]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨c, hw⟩ := hard_widths h.compact h.convex hv (by positivity) h.perimeter
  refine (vol_le_widths h.compact hw (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  nlinarith [show k ^ 2 * √N ^ 2 = k ^ 2 * N by rw [Real.sq_sqrt hn.le],
    mul_nonneg (sq_nonneg k) hn.le]

private lemma wall_exits (hk : 0 < k) (ha : 0 < a) (hb : a / 2 ≤ b)
    (hN : 1 ≤ N) (h : HardBox ρ k N Λ) (hint : (interior Λ).Nonempty)
    {S : Finset Site} (hc : LatConvex S) {τ : Plane} (hs : ∀ p ∈ S, triPoint b p + τ ∈ Λ)
    {v : Site} (hv : v ≠ 0) (h1 : hexNat v = 1) :
    (Gen.exits S v : ℝ) ≤ (4 * k / (√3 * a) + 4) * √N := by
  have hb0 : 0 < b := by linarith
  have hs1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  let w := k * √N / (√3 * b)
  have hw : 0 ≤ w := by unfold w; positivity
  have h2 := exits_card hc hv (W := ⌈w⌉₊) fun p hp q hq => by
    have ht := dt_le h.compact h.convex hint (by positivity) h.perimeter hb0 (hs p hp) (hs q hq) v
    rw [h1, Nat.cast_one, Real.sqrt_one, one_mul] at ht
    exact_mod_cast ht.trans (Nat.le_ceil _)
  have h3 : w ≤ 2 * k / (√3 * a) * √N := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * k * √N * √3 by positivity)]
  rw [h1, Nat.cast_one, Real.sqrt_one, mul_one] at h2
  rw [← Gen.exits_neg, Gen.exits]
  simp only [sub_neg_eq_add]
  refine h2.trans ?_
  rw [show 4 * k / (√3 * a) = 2 * (2 * k / (√3 * a)) by ring]
  linarith [Nat.ceil_lt_add_one hw]

/-- Exactly `N` sites, with uniform interior discs and directional exit bounds. -/
theorem hard_sites (ha : 0 < a) (hk : 0 < k) :
    ∃ c L : ℝ, 0 < c ∧ 0 < L ∧ ∀ᶠ N : ℕ in atTop,
      c / √N ≤ 1 / 2 ∧ ∀ ρ : ℝ, 0 < ρ → √3 / 2 * a ^ 2 ≤ 1 / ρ →
      ∀ Λ : Set Plane, HardBox ρ k N Λ → ∃ (τ : Plane) (S : Finset Site),
        S.card = N ∧ LatConvex S ∧
        (∀ p ∈ S, Metric.closedBall (τ + triPoint (a * (1 - c / √N)) p) (a / 4) ⊆ Λ) ∧
        (Gen.exits S (1, 0) : ℝ) ≤ L * √N ∧ (Gen.exits S (0, 1) : ℝ) ≤ L * √N := by
  let ω := √3 / 2 * a ^ 2
  have hw : 0 < ω := by unfold ω; positivity
  let c := a * k / ω
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, 4 * k / (√3 * a) + 4, hc, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, Low.sqrt_small c (show (0 : ℝ) < 1 / 2 by norm_num)]
    with N hN hNc
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hs := Real.sqrt_pos.mpr hn
  have hss := Real.mul_self_sqrt hn.le
  let t := c / √N
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 / 2 := by
    rw [div_le_iff₀ hs]
    exact le_of_mul_le_mul_right (by rw [mul_assoc, hss]; exact hNc) hs
  refine ⟨ht', fun ρ hρ hρa Λ hΛ => ?_⟩
  let b := a * (1 - t)
  have hb : a / 2 ≤ b := by unfold b; nlinarith
  have hb0 : 0 < b := by linarith
  have hv : volume Λ ≠ 0 := by rw [hΛ.area]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hint := interior_nonempty_of_volume hΛ.compact hΛ.convex hv
  obtain ⟨c', hw'⟩ := hard_widths hΛ.compact hΛ.convex hv (by positivity) hΛ.perimeter
  let A := erode (2 * (a / 4)) Λ
  have hsub : A ⊆ Λ := erode_sub hΛ.convex _
  have hAc : IsCompact A := hΛ.compact.of_isClosed_subset (erode_closed hΛ.compact.isClosed _) hsub
  have hAv := vol_erode hΛ.compact hΛ.convex hw' (fun _ => by positivity) (s := 2 * (a / 4)) (by positivity)
  have hAt : volume A ≠ ∞ := hAc.measure_lt_top.ne
  have h1 : ENNReal.ofReal (N * (√3 / 2 * b ^ 2)) ≤ volume A := by
    rw [hΛ.area, ← ENNReal.ofReal_toReal hAt, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hAv
    refine (ENNReal.ofReal_le_iff_le_toReal hAt).mpr ?_
    have harea : N * ω ≤ N / ρ := by
      rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hρa hn.le
    have htN : t * N = c * √N := by
      rw [div_mul_eq_mul_div, div_eq_iff hs.ne', mul_assoc, hss]
    have he : N * ω * t = a * k * √N := by
      rw [show N * ω * t = t * N * ω by ring, htN, show c = a * k / ω from rfl]
      field_simp
    have hb2 : √3 / 2 * b ^ 2 ≤ ω * (1 - t) := by
      rw [show √3 / 2 * b ^ 2 = ω * (1 - t) ^ 2 by unfold b ω; ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hw.le
    linarith [mul_le_mul_of_nonneg_left hb2 hn.le]
  obtain ⟨τ, hτ⟩ := exists_translate hb0 hAc hN h1
  have hfin := finite_lattice hb0 hAc.isBounded τ
  have hmem : ∀ p, p ∈ hfin.toFinset ↔ triPoint b p + τ ∈ A := fun p => hfin.mem_toFinset
  have hcard : N ≤ hfin.toFinset.card := by rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hτ
  obtain ⟨S, hS, hSN, hSL⟩ := exists_initial (latConvex_of_convex (erode_convex hΛ.convex _) τ hmem) hcard
  have hSA : ∀ s ∈ S, triPoint b s + τ ∈ A := fun s hs => (hmem s).mp (hS hs)
  have hex := fun {v : Site} => wall_exits hk ha hb hN hΛ hint hSL
    (fun p hp => hsub (hSA p hp)) (v := v)
  refine ⟨τ, S, hSN, hSL, fun s hs => ?_, hex (by decide) (by decide), hex (by decide) (by decide)⟩
  rw [add_comm]
  exact erode_ball hΛ.convex (by positivity) (hSA s hs)

end LJ.Exp.Finite
