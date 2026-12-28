import LJExp.Trial.Normalize

/-! # The trial lower bound in Theorem 1.8

The trial works throughout the spacing interval, so taking the supremum
requires no selection of a maximiser. The chemical potential interval is
arbitrary. The last theorem allows the square size to be chosen independently
of the period of the trial crystal.
-/

open Set Filter Topology
namespace LJ.Exp
open LJ LJ.LowStatement Trial

variable {m n tp : ℝ} {χ : ℝ → ℝ}

/-- The trial estimate at every spacing in one common interval.
The constants are uniform for bounded chemical potential. -/
theorem trial_lower (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η₀ : ℝ, 0 < κ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1/2 ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ μ₁ μ₂ : ℝ,
        ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ β₀ ∧
          ∀ β : ℝ, β₀ ≤ β → ∀ μ ∈ Icc μ₁ μ₂, ∀ t ∈ Icc (1-η₀) tp,
            refBranch m n χ κ β μ t ≤ pressure m n β μ + C * Real.exp (-c * β) := by
  let d := min (1/3 : ℝ) ((n-2)/2)
  have hd : 0 < d := lt_min (by norm_num) (by linarith)
  have hd' : d ≤ 1/3 := min_le_left _ _
  have hnd : 2 < n-d := by linarith [show d ≤ (n-2)/2 from min_le_right _ _]
  obtain ⟨k₁,e₁,D,hk₁,he₁,he',hD,h₁⟩ := uniform_block hn hm hχ htp hd (by linarith) hnd
  obtain ⟨k₂,e₂,C,hk₂,he₂,-,hC,h₂⟩ := Transport.physical_approximation hn hm hχ htp
  refine ⟨min k₁ k₂, min e₁ e₂, lt_min hk₁ hk₂, lt_min he₁ he₂, (min_le_left _ _).trans he', ?_⟩
  intro κ hk hk' μ₁ μ₂
  obtain ⟨a,ha,htrial⟩ := h₁ κ hk (hk'.trans (min_le_left _ _))
  obtain ⟨a',ha',hphys⟩ := h₂ κ hk
  let α := min a a'
  have hα := lt_min ha ha'
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((htrial α hα (min_le_left _ _)).and
    (hphys α hα (min_le_right _ _)))
  obtain ⟨B,hB,hp⟩ := PressureSize.pressure_bounded hn hm
    (show 0 ≤ max |μ₁| |μ₂| from (abs_nonneg _).trans (le_max_left _ _))
  have hv := area_pos (ell_pos hn hm (show 0 < tp by linarith))
  have hs := Gen.spacing_pos hn hm
  refine ⟨α*d, (D+C+1+B * (20 * (2 * Gen.spacing m n) + 100)) / area (ell m n tp),
    max 1 b, mul_pos hα hd, by positivity, le_max_left _ _, ?_⟩
  intro β hβ μ hμ t ht
  obtain ⟨hb₁,hb₂⟩ := max_le_iff.mp hβ
  obtain ⟨h₃,h₄⟩ := hb β hb₂
  have ht₁ : t ∈ Icc (1-e₁) tp := ⟨(sub_le_sub_left (min_le_left _ _) _).trans ht.1, ht.2⟩
  have ht₂ : t ∈ Icc (1-e₂) tp := ⟨(sub_le_sub_left (min_le_right _ _) _).trans ht.1, ht.2⟩
  exact branch_of_block hn hm htp ⟨by linarith [ht₁.1], ht.2⟩ hb₁ hα hd hd' hC hD
    (hp hb₁ (abs_le_max_abs_abs hμ.1 hμ.2))
    (h₄ κ ⟨le_rfl,hk'.trans (min_le_right _ _)⟩ t ht₂) (h₃ t ht₁ μ)

/-- The lower pressure inequality for the original supremum in `Statements`. -/
theorem pressure_ge_pRef (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∀ μ₁ μ₂ : ℝ, ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧
          ∀ β : ℝ, β₀ ≤ β → ∀ μ ∈ Icc μ₁ μ₂,
            pRef m n χ κ η tp β μ - C * Real.exp (-c * β) ≤ pressure m n β μ := by
  obtain ⟨k,e,hk,he,-,h⟩ := trial_lower hn hm hχ htp
  refine ⟨k,hk,fun κ hκ hκ' => ⟨e,he,?_⟩⟩
  intro η hη hη' μ₁ μ₂
  obtain ⟨c,C,b,hc,hC,hb,h₁⟩ := h κ hκ hκ' μ₁ μ₂
  refine ⟨c,C,b,hc,hC,zero_lt_one.trans_le hb,fun β hβ μ hμ => sub_le_iff_le_add.mpr ?_⟩
  refine csSup_le ((nonempty_Icc.mpr (by linarith : 1-η ≤ tp)).image _) ?_
  rintro _ ⟨t,ht,rfl⟩
  exact h₁ β hβ μ hμ t ⟨(sub_le_sub_left hη' _).trans ht.1,ht.2⟩

/-- The lower field of `Comparison.ReferenceBox` at any positive exponential
scale, including its integer part. The reference area is the full `L²`. -/
theorem trial_square_lower (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∀ μ₁ μ₂ α : ℝ, 0 < α → ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧
          ∀ β : ℝ, β₀ ≤ β → ∀ L : ℝ, Comparison.Scale α β L → ∀ μ ∈ Icc μ₁ μ₂,
            β * pRef m n χ κ η tp β μ * L ^ 2 - C * β * L ^ 2 * Real.exp (-c * β) ≤
              Low.lX m n β μ (L - 3) := by
  obtain ⟨k,hk,h⟩ := pressure_ge_pRef hn hm hχ htp
  refine ⟨k,hk,fun κ hκ hκ' => ?_⟩
  obtain ⟨e,he,h₁⟩ := h κ hκ hκ'
  refine ⟨e,he,?_⟩
  intro η hη hη' μ₁ μ₂ α hα
  obtain ⟨c,C,b,hc,hC,hb,hp⟩ := h₁ η hη hη' μ₁ μ₂
  obtain ⟨K,hK,hs⟩ := pressure_size_shift hn hm
    (show 0 ≤ max |μ₁| |μ₂| from (abs_nonneg _).trans (le_max_left _ _))
  obtain ⟨r,b',hr,hb',hr'⟩ := Comparison.large_scale hn hα hc 4
  refine ⟨r,C+K,max b b',hr,by positivity,hb.trans_le (le_max_left _ _),?_⟩
  intro β hβ L hL μ hμ
  obtain ⟨hb₁,hb₂⟩ := max_le_iff.mp hβ
  have hb₃ := hb'.trans hb₂
  have hb₄ := hb.trans_le hb₁
  obtain ⟨h₄,-,hf,hw⟩ := hr' hb₂ hL
  have h₂ := mul_le_mul_of_nonneg_left (hp β hb₁ μ hμ) (show 0 ≤ β * L ^ 2 by positivity)
  have h₃ := (abs_le.mp (hs hb₃ (abs_le_max_abs_abs hμ.1 hμ.2) h₄)).1
  linarith only [h₂, h₃, mul_le_mul_of_nonneg_left hw (show 0 ≤ K*β by positivity),
    mul_le_mul_of_nonneg_left hf (show 0 ≤ C*β*L^2 by positivity)]

end LJ.Exp
