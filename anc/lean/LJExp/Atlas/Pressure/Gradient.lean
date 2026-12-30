import LJExp.Atlas.Pressure.Coupling

/-! # The local coupling at the reference mass, for arbitrary integer radii -/

open Filter Set
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas
open LJ Deformation Vibration
variable {m n tp : ℝ} {χ : ℝ → ℝ}

theorem chart_gradient (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η : ℝ, 0 < κ₀ ∧ 0 < η ∧ η ≤ 1/2 ∧ ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∃ C R q₀ : ℝ, 0 < C ∧ 4 ≤ R ∧ 0 < q₀ ∧ q₀ ≤ 1/10000 ∧
      ∃ D : ℕ, 100 ≤ D ∧
      ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] {β t : ℝ}, 0 < β → t ∈ Icc (1-η) tp →
      ∀ {I J : Type} [Fintype I] [Fintype J] {y : I → Plane} {K : I → Prop} {q : ℝ},
      0 < q → q ≤ q₀ → (∀ i j, i ≠ j → aLJ/2 ≤ ‖y i-y j‖) →
      (∀ i j, ‖y i-y j‖ ≤ M*aLJ) → (∃ i, K i) →
      ∀ (s : Labels.Stars (Gap.far K y R) q y) (e : J ↪ I)
        (T : (J → Plane) →L[ℝ] (I → Plane)),
        (∀ i, K i ↔ i ∉ range e) → (∀ x i, T x (e i) = x i) → (∀ x, Labels.Locked K (T x)) →
        ∀ (z : Labels.Flag I) (j : ℕ), 1 ≤ j → D*j ≤ M →
        deep K y z.1 (D*(j:ℝ)) →
        let F := model m n χ κ β (ell m n t) M s T
        let H := Kper m n χ κ β (ell m n t) M
        let u := mass M/2
        ∃ μ, Euclidean.Coupled (Euclidean.prob (Euclidean.potential F u))
          (Euclidean.prob (Euclidean.potential H u)) μ ∧
          Vibration.Mean μ (fun x => Pressure.G (Gap.box j)
            (Pressure.field s z (T ((Euclidean.pack J).symm x.1)) -
              Pressure.periodic M ((Euclidean.pack (Tor M)).symm x.2))) C := by
  obtain ⟨k,η,_,_,_,_,P,_,_,R,q₀,_,hk,_,hη,hη',_,_,_,_,_,hP,_,_,hR,hq,hq',h⟩ :=
    Pressure.wide_coupling hn hm hχ htp
  refine ⟨k,η,hk,hη,hη',fun κ hκ hκ' => ⟨P,R,q₀,hP,hR,hq,hq',640,by decide,?_⟩⟩
  filter_upwards [h] with M hM
  intro inst β t hb ht I J instI instJ y K q h₁ h₂ hs _ _ s e T he hT hl z j hj hm' hz
  obtain ⟨_,_,_,_,_,_,hu⟩ := hM hκ hκ' hb ht h₁ h₂ hs s e T he hT hl
  obtain ⟨_,_,_,_,_,hlocal⟩ := hu (mass M/2) (half_pos (mass_pos M))
  obtain ⟨μ,hμ,_,hg,_⟩ := hlocal z (2*j) (by omega) (by omega)
    (hz.mono (by push_cast; linarith [show 1 ≤ (j:ℝ) by exact_mod_cast hj]))
  rw [show 2*j/2 = j by omega] at hg
  exact ⟨μ,hμ,hg⟩

end LJ.Exp.Atlas
