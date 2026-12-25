import LJLocal.GenUpper
import LJLocal.GenPerim

/-!
# The perimeter bound near regular points
-/

open Filter Topology MeasureTheory Set Metric
open Real (pi_pos)
open scoped Real

namespace LJ.Gen

open LJ
open LJ.Perim (rho Bs ga)
open OAI.SharpPlanar (hexNat)

/-- The configuration at spacing one. -/
noncomputable def un {N : ℕ} (x : Fin N → Plane) : Fin N → Plane := fun i => aLJ⁻¹ • x i

lemma norm_un {N : ℕ} (x : Fin N → Plane) (i j : Fin N) :
    ‖un x i - un x j‖ ^ 2 = sq aLJ x i j := by
  unfold un sq
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr aLJ_pos).le, mul_pow, inv_pow]
  field_simp

/-- A regular point, at spacing one. -/
structure UReg {N : ℕ} (R : ℝ) (y : Fin N → Plane) (i : Fin N) (Q : Plane ≃ₗᵢ[ℝ] Plane)
    (σ : ℤ × ℤ → Fin N) : Prop where
  near : ∀ p, ‖triPoint 1 p‖ ≤ R + 1 → ‖y (σ p) - y i - Q (triPoint 1 p)‖ ≤ 1 / 4
  back : ∀ j, ‖y j - y i‖ ≤ R → ∃ p, ‖triPoint 1 p‖ ≤ R + 1 ∧ σ p = j

lemma triPoint_aLJ (p : ℤ × ℤ) : triPoint aLJ p = aLJ • triPoint 1 p := by
  rw [triPoint_resc one_pos, div_one]

lemma ureg_of_good {N : ℕ} {R : ℝ} {x : Fin N → Plane} {i : Fin N}
    (h : Local.Good (aLJ * R) (aLJ / 4) x i) : ∃ Q σ, UReg R (un x) i Q σ := by
  have ha := aLJ_pos
  obtain ⟨Q, σ, h1, h2⟩ := h
  have e : ∀ v : Plane, ‖aLJ • v‖ = aLJ * ‖v‖ := fun v => by
    rw [norm_smul, Real.norm_of_nonneg ha.le]
  have hx : ∀ j, x j = aLJ • un x j := fun j => by
    unfold un; rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have e2 : ∀ p, ‖triPoint aLJ p‖ ≤ aLJ * R + aLJ ↔ ‖triPoint 1 p‖ ≤ R + 1 := fun p => by
    rw [triPoint_aLJ, e, ← mul_add_one, mul_le_mul_iff_right₀ ha]
  refine ⟨Q, σ, fun p hp => ?_, fun j hj => ?_⟩
  · have h3 := (h1 p ((e2 p).mpr hp)).trans (min_le_left _ _)
    rw [hx, hx, triPoint_aLJ, map_smul, ← smul_sub, ← smul_sub, e] at h3
    refine le_of_mul_le_mul_left (h3.trans (le_of_eq (by ring))) ha
  · obtain ⟨p, hp, rfl⟩ := h2 j (by
      rw [hx, hx i, ← smul_sub, e]; exact mul_le_mul_of_nonneg_left hj ha.le)
    exact ⟨p, (e2 p).mp hp, rfl⟩

lemma one_le_norm_tri {p : ℤ × ℤ} (hp : p ≠ 0) : 1 ≤ ‖triPoint 1 p‖ := by
  have h1 := norm_triPoint_sq 1 p
  have h2 := one_le_hexNat ⟨p, hp⟩
  dsimp only at h2
  refine (pow_le_pow_iff_left₀ zero_le_one (norm_nonneg _) two_ne_zero).mp ?_
  rw [h1]; linarith

lemma tri_zero : triPoint 1 (0 : ℤ × ℤ) = 0 := by
  have := norm_triPoint_sq 1 (0 : ℤ × ℤ)
  have h0 : hexNat (0 : ℤ × ℤ) = 0 := by decide
  rw [h0, Nat.cast_zero, mul_zero] at this
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)

lemma exists_near_unit (z : Plane) : ∃ p : ℤ × ℤ, ‖z - triPoint 1 p‖ ≤ 2 / 3 := by
  have ha := aLJ_pos
  obtain ⟨p, hp⟩ := Local.exists_near_lattice (aLJ • z)
  refine ⟨p, ?_⟩
  rw [show Local.ev p = triPoint aLJ p from rfl, triPoint_aLJ, ← smul_sub, norm_smul,
    Real.norm_of_nonneg ha.le] at hp
  exact le_of_mul_le_mul_left (hp.trans (le_of_eq (by ring))) ha

namespace UReg

variable {N : ℕ} {R : ℝ} {y : Fin N → Plane} {i : Fin N} {Q : Plane ≃ₗᵢ[ℝ] Plane}
  {σ : ℤ × ℤ → Fin N} (h : UReg R y i Q σ)

include h

lemma inj {p q : ℤ × ℤ} (hp : ‖triPoint 1 p‖ ≤ R + 1) (hq : ‖triPoint 1 q‖ ≤ R + 1)
    (e : σ p = σ q) : p = q := by
  by_contra hne
  have h1 := h.near p hp
  have h2 := h.near q hq
  rw [← e] at h2
  have h3 := one_le_norm_tri (sub_ne_zero.mpr hne)
  rw [← triPoint_sub, ← Q.norm_map, map_sub] at h3
  have h4 : Q (triPoint 1 p) - Q (triPoint 1 q) =
      (y (σ p) - y i - Q (triPoint 1 q)) - (y (σ p) - y i - Q (triPoint 1 p)) := by abel
  rw [h4] at h3
  have := norm_sub_le (y (σ p) - y i - Q (triPoint 1 q)) (y (σ p) - y i - Q (triPoint 1 p))
  linarith

lemma sep (hR : 1 ≤ R) {j : Fin N} (hj : j ≠ i) : 3 / 4 ≤ ‖y j - y i‖ := by
  by_cases hd : ‖y j - y i‖ ≤ R
  · obtain ⟨p, hp, hpj⟩ := h.back j hd
    obtain ⟨p₀, hp₀, hpi⟩ := h.back i (by rw [sub_self, norm_zero]; linarith)
    have h0 : p₀ = 0 := by
      by_contra hne
      have h1 := h.near p₀ hp₀
      rw [hpi, sub_self, zero_sub, norm_neg, Q.norm_map] at h1
      linarith [one_le_norm_tri hne]
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact hj (by rw [← hpj, ← hpi, h0])
    have h1 := h.near p hp
    rw [hpj] at h1
    have h2 := one_le_norm_tri hp0
    have h3 := norm_le_norm_add_norm_sub' (Q (triPoint 1 p)) (y j - y i)
    rw [Q.norm_map, norm_sub_rev (Q _)] at h3
    linarith
  · linarith [not_le.mp hd]

lemma near_point (hR : 1 ≤ R) {w : Plane} (hw : ‖w - y i‖ ≤ R) : ∃ j, ‖w - y j‖ ≤ 1 := by
  obtain ⟨p, hp⟩ := exists_near_unit (Q.symm (w - y i))
  have h1 : ‖w - y i - Q (triPoint 1 p)‖ ≤ 2 / 3 := by
    have : w - y i - Q (triPoint 1 p) = Q (Q.symm (w - y i) - triPoint 1 p) := by
      rw [map_sub, Q.apply_symm_apply]
    rw [this, Q.norm_map]; exact hp
  have h2 : ‖triPoint 1 p‖ ≤ R + 1 := by
    have h3 := norm_le_norm_add_norm_sub' (triPoint 1 p) (Q.symm (w - y i))
    rw [Q.symm.norm_map, norm_sub_rev (triPoint 1 p)] at h3
    linarith
  refine ⟨σ p, ?_⟩
  have h3 := h.near p h2
  have h4 : w - y (σ p) = (w - y i - Q (triPoint 1 p)) - (y (σ p) - y i - Q (triPoint 1 p)) := by
    abel
  rw [h4]
  exact (norm_sub_le _ _).trans (by linarith)

/-- The smoothed configuration is large near a regular point. -/
lemma rho_ge {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hR : 2 / √c ≤ R) {w : Plane}
    (hw : ‖w - y i‖ ≤ 1) : Real.exp (-32) / c ≤ rho y c w := by
  classical
  have hs : 0 < √c := Real.sqrt_pos.mpr hc
  have hs2 : √c ^ 2 = c := Real.sq_sqrt hc.le
  have hs1 : √c ≤ 1 := Real.sqrt_le_one.mpr hc1
  set r := 1 / √c with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hs]; linarith
  have hr2 : r ^ 2 = 1 / c := by rw [hr, div_pow, hs2, one_pow]
  set k := ⌊r⌋₊ with hk
  have hk1 : (k : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hk2 : r < k + 1 := Nat.lt_floor_add_one r
  set S : Finset (ℤ × ℤ) := Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k with hS
  have hcard : (S.card : ℝ) = (2 * k + 1) ^ 2 := by
    rw [hS, Finset.card_product, Int.card_Icc]
    have : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
    rw [this]; push_cast; ring
  have hnorm : ∀ p ∈ S, ‖triPoint 1 p‖ ≤ 2 * k := by
    intro p hp
    rw [hS, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp
    have b1 : |(p.1 : ℝ)| ≤ k := abs_le.mpr ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
    have b2 : |(p.2 : ℝ)| ≤ k := abs_le.mpr ⟨by exact_mod_cast a3, by exact_mod_cast a4⟩
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [norm_triPoint_sq, hexNat_cast]
    have c1 := sq_le_sq' (abs_le.mp b1).1 (abs_le.mp b1).2
    have c2 := sq_le_sq' (abs_le.mp b2).1 (abs_le.mp b2).2
    nlinarith [sq_nonneg ((p.1 : ℝ) - p.2)]
  have hkR : 2 * (k : ℝ) ≤ R := by
    refine le_trans ?_ hR
    rw [show 2 / √c = 2 * r by rw [hr]; ring]; linarith
  have hinj : Set.InjOn σ (S : Set (ℤ × ℤ)) := fun p hp q hq e =>
    h.inj ((hnorm p hp).trans (by linarith)) ((hnorm q hq).trans (by linarith)) e
  have hterm : ∀ p ∈ S, Real.exp (-32) ≤ ga (2 * c) (y (σ p)) w := by
    intro p hp
    have g1 := h.near p ((hnorm p hp).trans (by linarith))
    have g2 : ‖w - y (σ p)‖ ≤ 4 * r := by
      have g3 : w - y (σ p) = (w - y i) - (y (σ p) - y i - Q (triPoint 1 p)) -
        Q (triPoint 1 p) := by abel
      rw [g3]
      refine (norm_sub_le _ _).trans ?_
      have g4 := norm_sub_le (w - y i) (y (σ p) - y i - Q (triPoint 1 p))
      rw [Q.norm_map]
      linarith [hnorm p hp]
    unfold ga
    refine Real.exp_le_exp.mpr ?_
    have g5 := pow_le_pow_left₀ (norm_nonneg _) g2 2
    rw [mul_pow, hr2] at g5
    have g6 := mul_le_mul_of_nonneg_left g5 (show 0 ≤ 2 * c by positivity)
    have g7 : 2 * c * (4 ^ 2 * (1 / c)) = 32 := by field_simp; norm_num
    linarith
  have h1 : (S.card : ℝ) * Real.exp (-32) ≤ ∑ j ∈ S.image σ, ga (2 * c) (y j) w := by
    rw [Finset.sum_image hinj, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hterm
  have h2 : ∑ j ∈ S.image σ, ga (2 * c) (y j) w ≤ rho y c w :=
    Finset.sum_le_univ_sum_of_nonneg fun j => (Perim.ga_pos _ _ _).le
  refine le_trans ?_ (h1.trans h2)
  rw [hcard, div_eq_mul_one_div, ← hr2, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact pow_le_pow_left₀ (by linarith) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) 2

end UReg

set_option maxHeartbeats 1000000 in
/-- The perimeter bound: `B(c) - B(u)` is at least of order `√N u^{-1/2}`, up to the number of
defective points. -/
theorem Bs_ge : ∃ c₃ C₃ : ℝ, 0 < c₃ ∧ 0 < C₃ ∧ ∀ (N : ℕ) (x : Fin N → Plane) (R c u : ℝ),
    1 ≤ N → 0 < c → c ≤ 1 → 1 ≤ R → 2 / √c ≤ R →
    N * Real.exp (-(2 * c * R ^ 2)) ≤ Real.exp (-32) / 2 →
    (Local.nBad (aLJ * R) (aLJ / 4) x : ℝ) ≤ N / 2 → 0 < u → u ≤ c / 2 → 1 ≤ N * u →
    √N * (c₃ / √u) - C₃ * (R ^ 2 * Local.nBad (aLJ * R) (aLJ / 4) x) ≤
      Bs (un x) c - Bs (un x) u := by
  classical
  set H := Real.exp (-32) ^ 2 / 4 with hH
  have hH0 : 0 < H := by positivity
  refine ⟨2 * H / π / 620, 2 * H, by positivity, by positivity,
    fun N x R c u hN hc hc1 hR hR2 htail hbad hu huc hNu => ?_⟩
  set y := un x with hy
  set G : Finset (Fin N) := Finset.univ.filter fun i => Local.Good (aLJ * R) (aLJ / 4) x i with hG
  set B : Finset (Fin N) := Finset.univ.filter fun i => ¬ Local.Good (aLJ * R) (aLJ / 4) x i with hB
  have hBc : (Local.nBad (aLJ * R) (aLJ / 4) x : ℝ) = B.card := by
    unfold Local.nBad
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hGB : (G.card : ℝ) + B.card = N := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (fun i => Local.Good (aLJ * R) (aLJ / 4) x i)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  rw [hBc] at hbad ⊢
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hreg : ∀ i ∈ G, ∃ Q σ, UReg R y i Q σ := fun i hi =>
    ureg_of_good (Finset.mem_filter.mp hi).2
  set A := ⋃ i ∈ G, closedBall (y i) 1 with hA
  set E := ⋃ i ∈ B, closedBall (y i) R with hE
  have mE : MeasurableSet E := Finset.measurableSet_biUnion _ fun i _ => measurableSet_closedBall
  have fE : volume E ≠ ⊤ :=
    measure_biUnion_ne_top (Finset.finite_toSet _) fun i _ => measure_closedBall_lt_top.ne
  have fA : volume A ≠ ⊤ :=
    measure_biUnion_ne_top (Finset.finite_toSet _) fun i _ => measure_closedBall_lt_top.ne
  -- areas
  have vE : volume.real E ≤ π * (R ^ 2 * B.card) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have : ∀ i ∈ B, volume.real (closedBall (y i) R) ≤ π * R ^ 2 := fun i _ => by
      rw [← Local.volume_ball_plane (y i) (by linarith : 0 ≤ R)]
      unfold Measure.real
      rw [Measure.addHaar_closedBall_eq_addHaar_ball]
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
    rw [nsmul_eq_mul]; ring
  have vA : 9 / 64 * π * G.card ≤ volume.real A := by
    have hdisj : (G : Set (Fin N)).PairwiseDisjoint fun i => ball (y i) (3 / 8) := by
      intro i hi j hj hij
      refine ball_disjoint_ball ?_
      obtain ⟨Q, σ, h⟩ := hreg j hj
      have := h.sep hR hij
      rw [dist_eq_norm]; linarith
    have h1 : volume.real (⋃ i ∈ G, ball (y i) (3 / 8)) = G.card * (π * (3 / 8) ^ 2) := by
      rw [measureReal_biUnion_finset hdisj (fun i _ => measurableSet_ball)
        (fun i _ => measure_ball_lt_top.ne),
        Finset.sum_congr rfl fun i _ => Local.volume_ball_plane (y i) (by norm_num : (0 : ℝ) ≤ 3 / 8),
        Finset.sum_const, nsmul_eq_mul]
    have h2 : (⋃ i ∈ G, ball (y i) (3 / 8)) ⊆ A := iUnion₂_mono fun i _ =>
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
    have h3 := measureReal_mono (μ := volume) h2 fA
    rw [h1] at h3
    linarith
  -- the density
  set h := Real.exp (-32) / (2 * c) with hh
  have hh0 : 0 ≤ h := by positivity
  have d1 : ∀ w ∈ A, 2 * h ≤ rho y c w := by
    intro w hw
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.mp hw
    obtain ⟨Q, σ, hr⟩ := hreg i hi
    rw [mem_closedBall, dist_eq_norm] at hwi
    refine le_trans (le_of_eq ?_) (hr.rho_ge hc hc1 hR2 hwi)
    rw [hh]; field_simp
  have d2 : ∀ w, w ∉ A → w ∉ E → rho y c w ≤ h := by
    intro w hwA hwE
    have far : ∀ j, R ≤ ‖w - y j‖ := by
      intro j
      by_contra hcon
      push Not at hcon
      by_cases hj : j ∈ B
      · exact hwE (mem_iUnion₂.mpr ⟨j, hj, by rw [mem_closedBall, dist_eq_norm]; exact hcon.le⟩)
      · have hjG : j ∈ G := by
          rw [hG, Finset.mem_filter]; rw [hB, Finset.mem_filter] at hj
          exact ⟨Finset.mem_univ _, not_not.mp fun hn => hj ⟨Finset.mem_univ _, hn⟩⟩
        obtain ⟨Q, σ, hr⟩ := hreg j hjG
        obtain ⟨k, hk⟩ := hr.near_point hR hcon.le
        by_cases hkB : k ∈ B
        · exact hwE (mem_iUnion₂.mpr ⟨k, hkB, by
            rw [mem_closedBall, dist_eq_norm]; linarith⟩)
        · refine hwA (mem_iUnion₂.mpr ⟨k, ?_, by rw [mem_closedBall, dist_eq_norm]; exact hk⟩)
          rw [hG, Finset.mem_filter]; rw [hB, Finset.mem_filter] at hkB
          exact ⟨Finset.mem_univ _, not_not.mp fun hn => hkB ⟨Finset.mem_univ _, hn⟩⟩
    have h1 : rho y c w ≤ N * Real.exp (-(2 * c * R ^ 2)) := by
      unfold rho
      refine (Finset.sum_le_card_nsmul _ _ (Real.exp (-(2 * c * R ^ 2))) fun j _ => ?_).trans
        (by simp)
      unfold ga
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (far j) 2)
        (show 0 ≤ 2 * c by positivity)
      linarith
    refine (h1.trans htail).trans ?_
    rw [hh]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith)
  -- the scale
  set v := c * u / (c - u) with hv
  have hcu : 0 < c - u := by linarith
  have hv0 : 0 < v := by positivity
  have hvu : v * c / (v + c) = u := by
    have : v + c = c ^ 2 / (c - u) := by rw [hv]; field_simp; ring
    rw [this, hv]; field_simp
  have hv2 : v ≤ 2 * u := by
    rw [hv, div_le_iff₀ hcu]; nlinarith
  have huv : u ≤ v := by
    rw [hv, le_div_iff₀ hcu]; nlinarith
  set t := √(N * v) with ht
  have ht2 : t ^ 2 = N * v := Real.sq_sqrt (by positivity)
  have ht1 : 1 ≤ t := Real.one_le_sqrt.mpr (hNu.trans (mul_le_mul_of_nonneg_left huv hN0.le))
  set m := ⌈40 * t⌉₊ with hm
  have hm1 : 40 * t ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ 41 * t := (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1' : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  have hmain := Perim.main y hc hv0 G mE fE hh0 d1 d2 hm1'
  rw [hvu, ← hA] at hmain
  -- numbers
  have he4 : Real.exp 4 ≤ 55 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    calc Real.exp 1 ^ 4 ≤ 2.7182818286 ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le h1.le 4
      _ ≤ 55 := by norm_num
  have k1 : v / (m : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤ N / 1600 := by
    have h1 : 1600 * (N * v) ≤ (m : ℝ) ^ 2 := by
      rw [← ht2]
      calc 1600 * t ^ 2 = (40 * t) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hm1 2
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have k2 : 1 / 10 * (N : ℝ) ≤ volume.real A - π * Real.exp 4 * (v / (m : ℝ) ^ 2 * (N : ℝ) ^ 2) := by
    have h1 : π * Real.exp 4 * (v / (m : ℝ) ^ 2 * (N : ℝ) ^ 2) ≤ π * 55 * (N / 1600) :=
      mul_le_mul (mul_le_mul_of_nonneg_left he4 pi_pos.le) k1 (by positivity) (by positivity)
    have h2 : (N : ℝ) / 2 ≤ G.card := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 9 / 64 * π by positivity)
    have h4 := mul_le_mul_of_nonneg_right Real.pi_gt_three.le hN0.le
    linarith
  have k3 : √N / (620 * √u) ≤ 1 / 10 * N / m := by
    have h1 : t ≤ 3 / 2 * (√N * √u) := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
      rw [ht2, mul_pow, mul_pow, Real.sq_sqrt hN0.le, Real.sq_sqrt hu.le]
      nlinarith
    have hsu : 0 < √u := Real.sqrt_pos.mpr hu
    have hsN : 0 < √N := Real.sqrt_pos.mpr hN0
    have hsN2 : √N * √N = N := Real.mul_self_sqrt hN0.le
    rw [div_le_div_iff₀ (by positivity) hm0]
    have h2 : (m : ℝ) ≤ 62 * (√N * √u) := by nlinarith
    calc √N * m ≤ √N * (62 * (√N * √u)) := mul_le_mul_of_nonneg_left h2 hsN.le
      _ = 62 * (√N * √N) * √u := by ring
      _ = 1 / 10 * N * (620 * √u) := by rw [hsN2]; ring
  have k4 : √N / (620 * √u) - π * (R ^ 2 * B.card) ≤
      (volume.real A - π * Real.exp 4 * (v / (m : ℝ) ^ 2 * (N : ℝ) ^ 2)) / m - volume.real E := by
    have := div_le_div_of_nonneg_right k2 hm0.le
    linarith
  have k5 := (mul_le_mul_of_nonneg_left k4 (sq_nonneg h)).trans hmain
  have e1 : h ^ 2 = H / c ^ 2 := by rw [hh, hH]; field_simp; ring
  rw [e1] at k5
  have k6 := mul_le_mul_of_nonneg_left k5 (show 0 ≤ 2 * c ^ 2 / π by positivity)
  refine le_trans (le_of_eq ?_) (k6.trans (le_of_eq ?_))
  · field_simp
  · field_simp

end LJ.Gen
