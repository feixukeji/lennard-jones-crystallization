import LJExp.Deformation.Finite.Korn

/-! # Controlling the displacement gradient by the squared-length strain -/

open Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation.Piece
open LJ Vibration Pinned

variable {M N R : ℕ} [NeZero M] {I : Type} {e : I ↪ Fin N}
  {z : Fin N → Low.Site} {p : Fin N → Plane} {ℓ δ : ℝ}

private lemma projection {a d : Plane} (ha : ‖a‖ = 1) (hl : 0 < ℓ) (hd : ‖d‖ ≤ ℓ / 128)
    {r : ℝ} (hr : |‖ℓ • a + d‖^2 - ℓ^2| ≤ r * ℓ^2) :
    (inner ℝ a d)^2 ≤ ℓ^2 * r^2 + ‖d‖^2 / 4096 := by
  rw [norm_add_sq_real,norm_smul,Real.norm_of_nonneg hl.le,ha,mul_one,real_inner_smul_left] at hr
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg d) hd 2) (sq_nonneg ‖d‖)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hl)
  linarith only [h₁,h₂,sq_nonneg (2 * ℓ * inner ℝ a d + 2 * ‖d‖^2),
    sq_nonneg (ℓ^2 * r), sq_nonneg (ℓ * ‖d‖)]

lemma axial_hex {α : Type} [Fintype α] {Y : α → Plane} {q : ℝ} {i j : α} (hij : j ≠ i)
    (hl : 0 < ℓ) (hg : Local.Hexagonal q (Gen.resc ℓ Y) i)
    {v : Low.Site} (hv : ‖triPoint 1 v‖ = 1) {d : Plane} (hd : ‖d‖ ≤ ℓ/128)
    (U : Plane ≃ₗᵢ[ℝ] Plane) (hy : Y j - Y i = U (triPoint ℓ v + d)) :
    axial v d ≤ ℓ^2 * Labels.deviation q (Gen.resc ℓ Y) i ^ 2 + ‖d‖^2 / 4096 := by
  have he : ‖Gen.resc ℓ Y j - Gen.resc ℓ Y i‖ =
      aLJ/ℓ * ‖ℓ • triPoint 1 v + d‖ := by
    rw [Labels.resc_norm hl,hy,U.norm_map,Local.triPoint_smul]
  have hA := aLJ_pos
  obtain ⟨ν,hν⟩ := hg
  have hh := (Labels.deviation_spec hν).2
  have h₁ : ‖Gen.resc ℓ Y j - Gen.resc ℓ Y i‖ ≤ 13/10 * aLJ := by
    rw [he]
    have hn := norm_add_le (ℓ • triPoint 1 v) d
    rw [norm_smul,Real.norm_of_nonneg hl.le,hv,mul_one] at hn
    refine (mul_le_mul_of_nonneg_left (show ‖ℓ • triPoint 1 v + d‖ ≤ 13/10 * ℓ by linarith)
      (div_pos hA hl).le).trans_eq ?_
    field_simp
  obtain ⟨k,hk⟩ := hh.cover j hij h₁
  have h₂ := hh.len k
  rw [hk,he,mul_pow] at h₂
  apply projection hv hl hd
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (div_pos hA hl))
  rw [← abs_of_nonneg (sq_nonneg (aLJ / ℓ)), ← abs_mul, mul_sub, ← mul_pow _ ℓ,
    div_mul_cancel₀ _ hl.ne', abs_of_nonneg (sq_nonneg (aLJ / ℓ))]
  exact h₂.trans_eq (by field_simp)

lemma axial_trivial {v : Low.Site} (hv : ‖triPoint 1 v‖ = 1) {d : Plane}
    (hd : ‖d‖ ≤ 1) : axial v d ≤ 1 := by
  have h := abs_real_inner_le_norm (triPoint 1 v) d
  rw [hv,one_mul] at h
  simpa [axial] using pow_le_pow_left₀ (abs_nonneg _) (h.trans hd) 2

theorem gradCost_budget (hz : Function.Injective z) (hfit : fits M z) (hM : 4 ≤ M)
    (hR : 4 ≤ R) (hf : filled R z e) (hp : ∀ i, i ∉ Set.range e → ‖p i‖ ≤ 1)
    {g : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) (hg' : ∀ i, i ∉ Set.range e → 1 ≤ g i)
    (hax : ∀ i j, ‖triPoint 1 (z j-z i)‖ = 1 →
      axial (z j-z i) (p j-p i) ≤ g i + g j + ‖p j-p i‖^2 / 4096) :
    gradCost z p ≤ weightSum 3 * (2048 * ∑ i, g i) := by
  let P := active M z e
  let Q := occupied M z
  let u := lift M z p
  let F : Tor M → ℝ := Function.extend (addr M z) g 0
  have ha := addr_inj hz hfit
  have hF (i) : F (addr M z i) = g i := ha.extend_apply g 0 i
  have h₀ (i) (hi : ¬ Q i) : F i = 0 := Function.extend_apply' (f := addr M z) g 0 i hi
  have hsum : ∑ i, g i = ∑ i, F i :=
    Fintype.sum_of_injective _ ha _ _ h₀ (fun i => (hF i).symm)
  have hn (i) : 0 ≤ F i := by
    by_cases hi : Q i
    · obtain ⟨j,rfl⟩ := hi; rw [hF]; exact hg _
    · exact (h₀ i hi).ge
  have hd (i) (hi : ¬P i) (hi' : Q i) : ‖u i‖ ≤ 1 ∧ 1 ≤ F i := by
    obtain ⟨j,rfl⟩ := hi'
    have hj : j ∉ Set.range e := by rintro ⟨k,rfl⟩; exact hi ⟨k,rfl⟩
    rw [hF]
    exact ⟨by rw [show u (addr M z j) = p j from lift_addr ha p j]; exact hp _ hj,hg' _ hj⟩
  rw [hsum]
  refine (gradCost_le hz hfit p).trans (mul_le_mul_of_nonneg_left
    (korn_absorb u ?_) (weightSum_nonneg 3))
  intro v hv i
  let j := i + offset M v.1
  change axial v.1 (u j-u i) ≤ F i + F j + ‖u j-u i‖^2 / 4096
  by_cases both : Q i ∧ Q j
  · obtain ⟨⟨a,ha'⟩,⟨b,hb'⟩⟩ := both
    have he := direction hfit a b v (unit_mem hM hv) (by rw [ha',hb'])
    have h := hax a b (by rw [he]; exact hv)
    rw [he, ← lift_addr ha p b, ← lift_addr ha p a, ← hF, ← hF, ha', hb'] at h
    exact h
  obtain ⟨hi,hj⟩ := no_free_hole (active_occupied M z e) (filled_collar M hf)
    (unit_mem hR hv) both
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  by_cases hqi : Q i
  · have hu : u j = 0 := lift_hole p (fun h => both ⟨hqi,h⟩)
    rw [hu, zero_sub]
    exact (axial_trivial hv (by rw [norm_neg]; exact (hd i hi hqi).1)).trans
      ((hd i hi hqi).2.trans (le_add_of_nonneg_right (hn j)))
  have hu : u i = 0 := lift_hole p hqi
  rw [hu, sub_zero]
  by_cases hqj : Q j
  · exact (axial_trivial hv (hd j hj hqj).1).trans
      ((hd j hj hqj).2.trans (le_add_of_nonneg_left (hn i)))
  rw [show u j = 0 from lift_hole p hqj, axial, inner_zero_right]
  simpa using add_nonneg (hn i) (hn j)

end LJ.Exp.Deformation.Piece
