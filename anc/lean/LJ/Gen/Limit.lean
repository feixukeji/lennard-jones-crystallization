import LJ.Gen.Mixture

/-!
# The limit of the direct profiles

As `σ → ∞` the direct profiles, divided by `cDir σ`, converge uniformly to a radial pair with
`f(1) = -1`, `f'(1) = 0`, double zeros at the other nodes, `f(0) = 6`, `g(0) = 0`, `g ≥ 0` and
`f ≤ 0` on `[1, ∞)`.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace LJ

open OAI.SharpPlanar (b b_pos b_sq hexNat h Node X CardinalData K hexNode)
open LJCheck (tgJ dirA dirB HJ Sol dirFree dD rj th exN Interp lcd)

/-- Values and slopes of the limiting target `-e^{as} 1_{s = 1}` at the nodes. -/
noncomputable def uL (s : ℝ) : ℝ := if s = 1 then -Real.exp (π * h) else 0
noncomputable def uL' (s : ℝ) : ℝ := if s = 1 then -(π * h * Real.exp (π * h)) else 0

lemma memℓp_lim (e : CardinalData) {u0 u1 : ℝ → ℝ} {D : ℝ}
    (h0 : ∀ n : Node, |u0 n.val| ≤ D * Real.exp (-OAI.SharpPlanar.kappa * (n.val : ℝ)))
    (h1 : ∀ n : Node, |u1 n.val| ≤ D * Real.exp (-OAI.SharpPlanar.kappa * (n.val : ℝ)))
    (hD : 0 ≤ D) :
    Memℓp (jet (fun s => u0 s - K e 0 s) (fun s => u1 s - K e 1 s)) 1 := by
  obtain ⟨M0, m0, b0⟩ := bound_K e 0
  obtain ⟨M1, m1, b1⟩ := bound_K e 1
  refine memℓp_jet (A := D + (M0 + M1)) OAI.SharpPlanar.kappa_pos (by positivity) (fun n => ?_)
    (fun n => ?_)
  · have he := (Real.exp_pos (-OAI.SharpPlanar.kappa * (n.val : ℝ))).le
    have h2 := b0 n.val (Nat.cast_nonneg _)
    have h3 := abs_sub (u0 n.val) (K e 0 n.val)
    have h4 := h0 n
    have h5 := mul_nonneg m1 he
    linarith
  · have he := (Real.exp_pos (-OAI.SharpPlanar.kappa * (n.val : ℝ))).le
    have h2 := b1 n.val (Nat.cast_nonneg _)
    have h3 := abs_sub (u1 n.val) (K e 1 n.val)
    have h4 := h1 n
    have h5 := mul_nonneg m0 he
    linarith

theorem exists_limit : ∃ p q : CardinalData, Interp uL uL' p q ∧
    (p.c₀ = dD 0 ∧ p.d₀ = dD 1 ∧ p.C = dD 2) ∧ (q.c₀ = dD 3 ∧ q.d₀ = dD 4 ∧ q.C = dD 5) := by
  obtain ⟨_, _, _, env⟩ := LJCert.tauEnv
  set k := OAI.SharpPlanar.kappa with hk
  have ha := ah_pos
  set D := (1 + π * h) * Real.exp (π * h) * Real.exp k with hD
  have hD0 : 0 ≤ D := by positivity
  have hone : ∀ n : Node, ∀ {x : ℝ}, |x| ≤ (1 + π * h) * Real.exp (π * h) →
      |if (n.val : ℝ) = 1 then x else 0| ≤ D * Real.exp (-k * (n.val : ℝ)) := by
    intro n x hx
    split
    · rename_i h1
      rw [h1, hD, mul_assoc _ (Real.exp k), ← Real.exp_add]
      simpa using hx
    · rw [abs_zero]; positivity
  have b0 : ∀ n : Node, |uL n.val| ≤ D * Real.exp (-k * (n.val : ℝ)) := fun n =>
    hone n (by rw [abs_neg, abs_of_pos (Real.exp_pos _)]; nlinarith [Real.exp_pos (π * h)])
  have b1 : ∀ n : Node, |uL' n.val| ≤ D * Real.exp (-k * (n.val : ℝ)) := fun n =>
    hone n (by rw [abs_neg, abs_of_pos (by positivity)]; nlinarith [Real.exp_pos (π * h)])
  obtain ⟨x, h1, h2⟩ := LJCheck.exists_sol env.hA
    (memℓp_lim (⟨dD 5, dD 3, dD 4, 0⟩ : CardinalData) b0 b1 hD0)
    (memℓp_lim (⟨dD 2, dD 0, dD 1, 0⟩ : CardinalData) (u0 := fun _ => 0) (u1 := fun _ => 0)
      (D := 0) (fun n => by simp) (fun n => by simp) le_rfl)
  set p : CardinalData := ⟨dD 2, dD 0, dD 1, x.1⟩ with hp
  set q : CardinalData := ⟨dD 5, dD 3, dD 4, x.2⟩ with hq
  refine ⟨p, q, ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩, ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩⟩
  · rw [LJCheck.HJ_zero]; exact (interpolation_of_eq p q uL uL' h1 n).1
  · rw [LJCheck.HJ_one]; exact (interpolation_of_eq p q uL uL' h1 n).2
  · rw [LJCheck.HJ_zero]; exact (interpolation_of_eq q p (fun _ => 0) (fun _ => 0) h2 n).1
  · rw [LJCheck.HJ_one]; exact (interpolation_of_eq q p (fun _ => 0) (fun _ => 0) h2 n).2

/-! ### Convergence of the data -/

lemma rj_exp {σ : ℝ} (hσ : 36269 / 10000 ≤ σ) {j : ℕ} (hj : j ≤ 2) :
    0 ≤ rj j σ ∧ rj j σ ≤ 7 / 1000 * Real.exp (-(σ - 36269 / 10000)) := by
  have h1 := LJCheck.rj_decay hj (t0 := 36269 / 10000) (by norm_num) hσ
  have h2 := (LJCheck.rj_small (t := 36269 / 10000) le_rfl hj).2.2
  have h3 := LJCheck.rj_nonneg hj (by linarith : 18 / 5 ≤ σ)
  refine ⟨h3, h1.trans ?_⟩
  have h4 : Real.exp (-2 * (σ - 36269 / 10000)) ≤ Real.exp (-(σ - 36269 / 10000)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h5 := Real.exp_pos (-2 * (σ - 36269 / 10000))
  nlinarith

lemma node_diff {σ : ℝ} (hσ : 36269 / 10000 ≤ σ) (n : Node) :
    |tgJ σ (dirA σ) (dirB σ) 0 0 n.val - uL n.val| +
      |tgJ σ (dirA σ) (dirB σ) 0 1 n.val - uL' n.val| ≤
      101 * σ ^ 2 * Real.exp (-(σ - 36269 / 10000)) *
        Real.exp (-(1877 / 10000) * (n.val : ℝ)) := by
  obtain ⟨a0, a1⟩ := ah_bounds
  have hr1 : (1 : ℝ) ≤ (n.val : ℝ) := by exact_mod_cast n.2.1
  have hE := Real.exp_pos (-(σ - 36269 / 10000))
  by_cases hn : (n.val : ℝ) = 1
  · obtain ⟨x0, x1⟩ := rj_exp hσ (j := 1) (by norm_num)
    obtain ⟨y0, y1⟩ := rj_exp hσ (j := 2) le_rfl
    unfold uL uL'
    rw [if_pos hn, if_pos hn, hn, LJCheck.tgJ_zero, tgJ_one']
    set X := rj 1 σ with hX
    set Y := rj 2 σ with hY
    have eA : dirA σ = -1 - X + σ * (Y - X) := by
      unfold dirA dirB; rw [hX, hY]; unfold rj; ring
    have eB : dirB σ = -(σ * (1 + X)) := by unfold dirB; rw [hX]; unfold rj; ring
    set E := Real.exp (-(σ - 36269 / 10000)) with hEd
    set e := Real.exp (π * h) with he
    have he0 : 0 < e := Real.exp_pos _
    have he1 : e ≤ 15 / 2 := by
      have h1 := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      calc e ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp 1 ^ 2 := h2
        _ ≤ 2.7182818286 ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h1.le 2
        _ ≤ 15 / 2 := by norm_num
    have e0 : Real.exp (π * h * 1 - σ * (1 - 1)) = e := by rw [he]; congr 1; ring
    rw [e0, eA, eB]
    have r1 : e * (-1 - X + σ * (Y - X) + (1 - 1) * -(σ * (1 + X)) + (1 - 1) * (1 - 1) * 0) - -e =
        e * (-X + σ * (Y - X)) := by ring
    have r2 : e * ((π * h - σ) * (-1 - X + σ * (Y - X) + (1 - 1) * -(σ * (1 + X))) +
        -(σ * (1 + X))) - -(π * h * e) =
        e * (π * h * (-X + σ * (Y - X)) - σ ^ 2 * (Y - X)) := by ring
    rw [r1, r2, abs_mul, abs_mul, abs_of_pos he0]
    have hσ0 : 0 < σ := by linarith
    have z1 : |-X + σ * (Y - X)| ≤ (1 + σ) * (7 / 1000 * E) := by
      rw [abs_le]; constructor <;> nlinarith [mul_nonneg hσ0.le x0, mul_nonneg hσ0.le y0,
        mul_le_mul_of_nonneg_left x1 hσ0.le, mul_le_mul_of_nonneg_left y1 hσ0.le]
    have z2 : |σ ^ 2 * (Y - X)| ≤ σ ^ 2 * (7 / 1000 * E) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [abs_le]; constructor <;> linarith
    have z3 : |π * h * (-X + σ * (Y - X)) - σ ^ 2 * (Y - X)| ≤
        126 / 100 * ((1 + σ) * (7 / 1000 * E)) + σ ^ 2 * (7 / 1000 * E) := by
      refine (abs_sub _ _).trans (add_le_add ?_ z2)
      rw [abs_mul, abs_of_pos a0]
      exact mul_le_mul a1 z1 (abs_nonneg _) (by norm_num)
    have z4 : Real.exp (-(1877 / 10000) * 1) ≥ 8 / 10 := by
      have := Real.add_one_le_exp (-(1877 / 10000 : ℝ) * 1)
      linarith
    have z5 : |-X + σ * (Y - X)| + |π * h * (-X + σ * (Y - X)) - σ ^ 2 * (Y - X)| ≤
        3 * σ ^ 2 * (7 / 1000 * E) := by
      have : 226 / 100 * (1 + σ) ≤ 2 * σ ^ 2 := by nlinarith
      have h7 : 0 ≤ 7 / 1000 * E := by positivity
      nlinarith
    calc e * |-X + σ * (Y - X)| + e * |π * h * (-X + σ * (Y - X)) - σ ^ 2 * (Y - X)|
        = e * (|-X + σ * (Y - X)| + |π * h * (-X + σ * (Y - X)) - σ ^ 2 * (Y - X)|) := by ring
      _ ≤ 15 / 2 * (3 * σ ^ 2 * (7 / 1000 * E)) := mul_le_mul he1 z5 (by positivity) (by norm_num)
      _ ≤ 101 * σ ^ 2 * E * (8 / 10) := by
          have : 0 ≤ σ ^ 2 * E := by positivity
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left z4 (by positivity)
  · have hn2 : (2 : ℝ) ≤ (n.val : ℝ) := by
      have h1 : n.val ≠ 1 := fun h => hn (by exact_mod_cast h)
      have h2 : 1 ≤ n.val := n.2.1
      exact_mod_cast (by omega : 2 ≤ n.val)
    obtain ⟨d1, d2⟩ := LJCheck.dir_bounds hσ
    unfold uL uL'
    rw [if_neg hn, if_neg hn, sub_zero, sub_zero]
    refine (node_raw hσ d1 d2 hr1).trans ?_
    have h1 : Real.exp (π * h * n.val - σ * (n.val - 1)) ≤ Real.exp (-(σ - 36269 / 10000)) *
        Real.exp (π * h * n.val - 36269 / 10000 * (n.val - 1)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    have h2 := node_exp hr1
    calc 100 / 55 * σ ^ 2 * ((n.val : ℝ) * Real.exp (π * h * n.val - σ * (n.val - 1)))
        ≤ 100 / 55 * σ ^ 2 * ((n.val : ℝ) * (Real.exp (-(σ - 36269 / 10000)) *
            Real.exp (π * h * n.val - 36269 / 10000 * (n.val - 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by linarith)) (by positivity)
      _ = 100 / 55 * σ ^ 2 * Real.exp (-(σ - 36269 / 10000)) *
            ((n.val : ℝ) * Real.exp (π * h * n.val - 36269 / 10000 * (n.val - 1))) := by ring
      _ ≤ 100 / 55 * σ ^ 2 * Real.exp (-(σ - 36269 / 10000)) *
            (55 * Real.exp (-(1877 / 10000) * (n.val : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 100 * (σ ^ 2 * Real.exp (-(σ - 36269 / 10000)) *
            Real.exp (-(1877 / 10000) * (n.val : ℝ))) := by ring
      _ ≤ 101 * (σ ^ 2 * Real.exp (-(σ - 36269 / 10000)) *
            Real.exp (-(1877 / 10000) * (n.val : ℝ))) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring

lemma cDir_pos {τ : ℝ} (hτ : 0 < τ) : 0 < cDir τ := by
  have := Mt_pos hτ
  unfold cDir; positivity

variable {P Q : ℝ → RadialPair} {C : ℝ} (F : IsFam P Q C) {p q : CardinalData}
  (hI : Interp uL uL' p q) (hp : p.c₀ = dD 0 ∧ p.d₀ = dD 1 ∧ p.C = dD 2)
  (hq : q.c₀ = dD 3 ∧ q.d₀ = dD 4 ∧ q.C = dD 5)

include F hI hp hq

/-- Uniform convergence of the normalised direct profiles. -/
theorem limit_close : ∃ w : ℝ → ℝ, (∀ σ, 0 ≤ w σ) ∧ Tendsto w atTop (𝓝 0) ∧
    ∀ σ, kappa < σ → ∀ s, 0 ≤ s →
      |(P σ).f s - cDir σ * (mkPair 0 p q).f s| ≤ cDir σ * w σ ∧
      |(P σ).g s - cDir σ * (mkPair 0 p q).g s| ≤ cDir σ * w σ := by
  obtain ⟨_, _, _, env⟩ := LJCert.tauEnv
  obtain ⟨C0, hC0, hbd⟩ := LJCheck.interp_bound (LJCheck.sys_bijective_of_blockOk env.hA)
  have hf := freeB_nonneg
  set w0 : ℝ → ℝ := fun σ => (101 + 3 * freeB) * (σ ^ 2 * Real.exp (-(σ - 36269 / 10000))) with hw0
  have w0n : ∀ σ, 0 ≤ w0 σ := fun σ => by rw [hw0]; positivity
  refine ⟨fun σ => C0 * w0 σ, fun σ => mul_nonneg hC0.le (w0n σ), ?_, fun σ hσ s hs => ?_⟩
  · have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul
      (C0 * ((101 + 3 * freeB) * Real.exp (36269 / 10000)))
    rw [mul_zero] at h1
    refine h1.congr fun σ => ?_
    rw [hw0]; dsimp only
    rw [show -(σ - 36269 / 10000) = 36269 / 10000 + -σ by ring, Real.exp_add]; ring
  · have ht := kappa_large.trans hσ.le
    have hσ0 : 0 < σ := kappa_pos.trans hσ
    have hc := cDir_pos hσ0
    set c := cDir σ with hcd
    obtain ⟨ps, qs, S, hPf, hPg⟩ := F.sol σ hσ
    obtain ⟨⟨s1, s2, s3⟩, s4, s5, s6⟩ := S.extra
    have hSI := S.interp
    obtain ⟨p1, p2, p3⟩ := hp
    obtain ⟨q1, q2, q3⟩ := hq
    set pd := lcd (-c) p ps with hpd
    set qd := lcd (-c) q qs with hqd
    have key : Interp (fun s => c * (tgJ σ (dirA σ) (dirB σ) 0 0 s - uL s))
        (fun s => c * (tgJ σ (dirA σ) (dirB σ) 0 1 s - uL' s)) pd qd := by
      refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩
      · rw [hpd, hqd, LJCheck.HJ_lcd, hI.a0, hSI.a0]; ring
      · rw [hpd, hqd, LJCheck.HJ_lcd, hI.a1, hSI.a1]; ring
      · rw [hpd, hqd, LJCheck.HJ_lcd, hI.b0, hSI.b0]; ring
      · rw [hpd, hqd, LJCheck.HJ_lcd, hI.b1, hSI.b1]; ring
    have hE := Real.exp_pos (-(σ - 36269 / 10000))
    have hσ1 : 1 ≤ σ ^ 2 := by nlinarith
    have hfree : ∀ i < 6, |-c * dD i + c * dirFree σ i| ≤
        c * (freeB * Real.exp (-(σ - 36269 / 10000))) := by
      intro i hi
      obtain ⟨x0, x1⟩ := rj_exp ht (j := 1) (by norm_num)
      have h1 := free_term hi
      have h2 := abs_nonneg ((LJCheck.dualD0 i : ℝ) / 1000000)
      have h3 := abs_nonneg ((LJCheck.dualD1 i : ℝ) / 1000000)
      have h4 : |dD i| ≤ freeB := by linarith
      rw [show -c * dD i + c * dirFree σ i = c * (dirFree σ i - dD i) by ring, abs_mul,
        abs_of_pos hc]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      unfold dirFree
      split
      · rw [sub_self, abs_zero]; positivity
      · rw [show th 1 1 σ * dD i - dD i = rj 1 σ * dD i by unfold rj; ring, abs_mul,
          abs_of_nonneg x0, mul_comm]
        refine mul_le_mul h4 (x1.trans ?_) x0 hf
        linarith
    have hthree : 3 * (c * (freeB * Real.exp (-(σ - 36269 / 10000)))) ≤ c * w0 σ := by
      rw [hw0]; dsimp only
      have h1 : freeB * Real.exp (-(σ - 36269 / 10000)) ≤
          freeB * (σ ^ 2 * Real.exp (-(σ - 36269 / 10000))) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hE.le hσ1) hf
      have h2 : 0 ≤ σ ^ 2 * Real.exp (-(σ - 36269 / 10000)) := by positivity
      have h3 := mul_le_mul_of_nonneg_left (by linarith :
        3 * (freeB * Real.exp (-(σ - 36269 / 10000))) ≤
          (101 + 3 * freeB) * (σ ^ 2 * Real.exp (-(σ - 36269 / 10000)))) hc.le
      linarith
    have x1 : exN pd ≤ c * w0 σ := by
      refine le_trans ?_ hthree
      have h0 := hfree 0 (by norm_num)
      have h1 := hfree 1 (by norm_num)
      have h2 := hfree 2 (by norm_num)
      change |-c * p.C + ps.C| + |-c * p.c₀ + ps.c₀| + |-c * p.d₀ + ps.d₀| ≤ _
      rw [p1, p2, p3, s1, s2, s3]
      linarith
    have x2 : exN qd ≤ c * w0 σ := by
      refine le_trans ?_ hthree
      have h0 := hfree 3 (by norm_num)
      have h1 := hfree 4 (by norm_num)
      have h2 := hfree 5 (by norm_num)
      change |-c * q.C + qs.C| + |-c * q.c₀ + qs.c₀| + |-c * q.d₀ + qs.d₀| ≤ _
      rw [q1, q2, q3, s4, s5, s6]
      linarith
    have x3 : ∀ n : Node, |c * (tgJ σ (dirA σ) (dirB σ) 0 0 n.val - uL n.val)| +
        |c * (tgJ σ (dirA σ) (dirB σ) 0 1 n.val - uL' n.val)| ≤
        c * w0 σ * Real.exp (-(1877 / 10000) * (n.val : ℝ)) := by
      intro n
      rw [abs_mul, abs_mul, abs_of_pos hc, ← mul_add, mul_assoc c]
      refine mul_le_mul_of_nonneg_left ((node_diff ht n).trans ?_) hc.le
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [hw0]; dsimp only
      have h2 : 0 ≤ freeB * (σ ^ 2 * Real.exp (-(σ - 36269 / 10000))) := by positivity
      linarith
    obtain ⟨y1, y2⟩ := hbd _ _ pd qd (c * w0 σ) key x1 x2 x3 s hs
    have hexp := exp_ah_le_one hs
    have e0 := Real.exp_pos (-(π * h) * s)
    have fin : ∀ x : ℝ, |x| ≤ C0 * (c * w0 σ) → |Real.exp (-(π * h) * s) * x| ≤
        c * (C0 * w0 σ) := by
      intro x hx
      rw [abs_mul, abs_of_pos e0]
      refine (mul_le_of_le_one_left (abs_nonneg _) hexp).trans (hx.trans (le_of_eq (by ring)))
    constructor
    · rw [hPf, mkPair_f]
      rw [hpd, hqd, LJCheck.HJ_lcd] at y1
      refine le_trans (le_of_eq ?_) (fin _ y1)
      congr 1; ring
    · rw [hPg, mkPair_g]
      rw [hpd, hqd, LJCheck.HJ_lcd] at y2
      refine le_trans (le_of_eq ?_) (fin _ y2)
      congr 1; ring

omit F hI hp hq in
/-- Far out the potentials of the family are nonpositive on `[1, ∞)`. -/
lemma phi_nonpos {σ s : ℝ} (hσ : kappa ≤ σ) (hs : 1 ≤ s) : phi σ s ≤ 0 := by
  have hσ0 := kappa_pos.trans_le hσ
  have ht := kappa_large.trans hσ
  have hM := Mt_pos hσ0
  obtain ⟨x0, -, -⟩ := LJCheck.rj_small ht (j := 1) (by norm_num)
  obtain ⟨y0, y1, -⟩ := LJCheck.rj_small ht (j := 2) le_rfl
  have h1 : 0 ≤ Mt σ + Mt' σ := by
    unfold Mt Mt'
    rw [Th_eq_th (by norm_num) (by linarith), Th_eq_th le_rfl (by linarith)]
    have e : σ * (6 * Real.exp (-σ) * th 1 1 σ) + (6 * Real.exp (-σ) * th 1 1 σ -
        σ * (6 * Real.exp (-σ) * th 2 1 σ)) =
        6 * Real.exp (-σ) * (1 + rj 1 σ + σ * rj 1 σ - σ * rj 2 σ) := by unfold rj; ring
    rw [e]
    have := mul_nonneg hσ0.le x0
    refine mul_nonneg (by positivity) (by linarith)
  rw [phi_eq hσ0]
  refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  nlinarith

/-- The limit is nonpositive on `[1, ∞)`. -/
theorem limit_nonpos {s : ℝ} (hs : 1 ≤ s) : (mkPair 0 p q).f s ≤ 0 := by
  obtain ⟨w, w0, wl, hw⟩ := limit_close F hI hp hq
  refine ge_of_tendsto wl ?_
  filter_upwards [eventually_gt_atTop kappa] with σ hσ
  have hσ0 := kappa_pos.trans hσ
  have h1 := (abs_le.mp (hw σ hσ s (by linarith)).1).1
  have h2 := (F.pair σ hσ0).le s (by linarith)
  have h3 := phi_nonpos hσ.le hs
  have h4 : cDir σ * (mkPair 0 p q).f s ≤ cDir σ * w σ := by linarith
  exact le_of_mul_le_mul_left h4 (cDir_pos hσ0)

/-- The transform of the limit is nonnegative. -/
theorem limit_g_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ (mkPair 0 p q).g y := by
  obtain ⟨w, w0, wl, hw⟩ := limit_close F hI hp hq
  have h0 : -(mkPair 0 p q).g y ≤ 0 := by
    refine ge_of_tendsto wl ?_
    filter_upwards [eventually_gt_atTop kappa] with σ hσ
    have hσ0 := kappa_pos.trans hσ
    have h1 := (abs_le.mp (hw σ hσ y hy).2).2
    have h2 := (F.pair σ hσ0).g_nonneg y hy
    have h4 : cDir σ * -(mkPair 0 p q).g y ≤ cDir σ * w σ := by linarith
    exact le_of_mul_le_mul_left h4 (cDir_pos hσ0)
  linarith

omit F hp hq

theorem limit_one : (mkPair 0 p q).f 1 = -1 := by
  have h1 := hI.a0 (⟨1, by decide⟩ : Node)
  simp only [Nat.cast_one] at h1
  rw [mkPair_f, h1]
  unfold uL
  rw [if_pos rfl, mul_one, mul_neg, ← Real.exp_add]; simp

/-- The values at the origin. -/
theorem limit_origin : (mkPair 0 p q).g 0 = 0 ∧ (mkPair 0 p q).f 0 = 6 := by
  have v : ∀ n : Node, (mkPair 0 p q).f n.val = if (n.val : ℝ) = 1 then -1 else 0 := by
    intro n
    rw [mkPair_f, hI.a0]
    unfold uL
    split
    · rename_i h1
      rw [h1, mul_one, mul_neg, ← Real.exp_add]; simp
    · rw [mul_zero]
  have v' : ∀ n : Node, (mkPair 0 p q).f' n.val = 0 := by
    intro n
    rw [mkPair_f', hI.a0, hI.a1]
    unfold uL uL'
    split <;> ring
  have g : ∀ n : Node, (mkPair 0 p q).g n.val = 0 := by
    intro n; rw [mkPair_g, hI.b0, mul_zero]
  have g' : ∀ n : Node, (mkPair 0 p q).g' n.val = 0 := by
    intro n; rw [mkPair_g', hI.b0, hI.b1]; ring
  obtain ⟨o1, o2⟩ := (mkPair 0 p q).origin_of_nodes (φ := fun s => if s = 1 then -1 else 0)
    (φ' := fun _ => 0) v v' g g'
  simp only [mul_zero, tsum_zero, neg_zero] at o1
  refine ⟨o1, ?_⟩
  have hz : ∀ mn : ℕ × ℕ, mn ≠ (0, 0) →
      (if ((LJCheck.q6 mn : ℕ) : ℝ) = 1 then (-1 : ℝ) else 0) = 0 := by
    intro mn hmn
    have h3 := LJCheck.q6_ge_three (mn := mn) (by simpa using hmn)
    rw [if_neg]
    intro h4
    have : LJCheck.q6 mn = 1 := by exact_mod_cast h4
    omega
  have hs : Summable fun mn : ℕ × ℕ =>
      (if ((LJCheck.q6 mn : ℕ) : ℝ) = 1 then (-1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {(0, 0)}) fun mn hmn => hz mn (by simpa using hmn)
  have h5 := (LJCheck.tsum_sector (F := fun n => if (n : ℝ) = 1 then (-1 : ℝ) else 0) hs).2
  rw [tsum_eq_single (0, 0) hz] at h5
  rw [o1, h5] at o2
  rw [o2]
  norm_num [LJCheck.q6]

end LJ
