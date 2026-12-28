import LJExp.Finite.Canonical

/-! # Length cutoff and the three mobile hexagon counts -/

namespace LJ.Exp.Finite

open Low (Site)

noncomputable def cap (α β : ℝ) : ℝ := ⌊Real.exp (α * β)⌋₊

lemma one_le_cap {α β : ℝ} (ha : 0 < α) (hb : 0 < β) : 1 ≤ cap α β := by
  unfold cap
  exact_mod_cast (Nat.le_floor (by simpa using Real.one_le_exp (mul_pos ha hb).le) :
    1 ≤ ⌊Real.exp (α * β)⌋₊)

noncomputable def wallHex (m n τ : ℝ) {N : ℕ} (x : Fin N → Plane) : ℝ :=
  hexCount τ (Gen.resc (Gen.spacing m n) x) id

noncomputable def torusHex (m n τ : ℝ) (b₁ b₂ : Site) {N : ℕ} (x : Fin N → Plane) : ℝ :=
  hexCount τ (Gen.resc (Gen.spacing m n) (lift m n b₁ b₂ x)) (fun i : Fin N => (i, 0))

noncomputable def frozenHex (ℓ τ : ℝ) (S : Finset Site) {N : ℕ} (x : Fin N → Plane) : ℝ :=
  hexCount τ (Gen.resc ℓ (Local.withFrozen ℓ S x)) Sum.inl

end LJ.Exp.Finite
