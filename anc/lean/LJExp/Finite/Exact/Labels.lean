import LJExp.Finite.Exact.Trial
import LJExp.Trial.Labels

/-! # Recovering labels on disconnected finite pieces and inserting the trial -/

open MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section
namespace LJ.Exp.Finite.Exact
open LJ.Low (Site sites)
open Pinned (ee ee_mono)

variable {S : Finset Site} {T : Set Site} {κ β ℓ m n a D : ℝ}

/-- The leftmost moved label has a fixed left neighbour, possibly outside
the piece. This also handles isolated sites. -/
lemma unique (hk : 0 < κ) (hk' : κ ≤ 1/200) (hl : 0 < ℓ)
    {v w : S → Plane} (hv : v ∈ safe κ ℓ T S) (hw : w ∈ safe κ ℓ T S)
    (σ : Equiv.Perm S)
    (hs : ∀ i, triPoint ℓ i.val + v i = triPoint ℓ (σ i).val + w (σ i)) :
    ∀ i, σ i = i := by
  by_contra! h
  let F := Finset.univ.filter fun i => σ i ≠ i
  have hF : F.Nonempty := by obtain ⟨i,hi⟩ := h; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmin⟩ := F.exists_min_image (fun j : S => j.val.1) hF
  let p := i.val-(1,0)
  have hp : ‖triPoint ℓ (i.val-p)‖ = ℓ := by
    rw [Gen.triPoint_one_norm _ hl,norm_unit _ (by simp [p]),mul_one]
  have h₁ : ∃ b : Plane,
      ‖(triPoint ℓ i.val+v i-b) - triPoint ℓ (i.val-p)‖ ≤ 2*κ * ‖triPoint ℓ (i.val-p)‖ ∧
      ‖(triPoint ℓ (σ i).val+w (σ i)-b) - triPoint ℓ ((σ i).val-p)‖ ≤
        2*κ * ‖triPoint ℓ ((σ i).val-p)‖ := by
    by_cases hj : p ∈ S
    · let j : S := ⟨p,hj⟩
      have he : σ j = j := by
        by_contra hne
        have h₂ := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hne⟩)
        simp [j,p] at h₂
      refine ⟨triPoint ℓ p+v j,?_,?_⟩
      · rw [show triPoint ℓ i.val+v i-(triPoint ℓ p+v j) - triPoint ℓ (i.val-p) = v i-v j
          by rw [Low.triPoint_sub' ℓ i.val p]; abel]
        exact hv.1 i j
      · have h₂ : triPoint ℓ p+v j = triPoint ℓ p+w j := by simpa only [he] using hs j
        rw [h₂,show triPoint ℓ (σ i).val+w (σ i)-(triPoint ℓ p+w j) - triPoint ℓ ((σ i).val-p) =
          w (σ i)-w j by rw [Low.triPoint_sub' ℓ (σ i).val p]; abel]
        exact hw.1 (σ i) j
    · have h₂ {x : S → Plane} (hx : x ∈ safe κ ℓ T S) (k : S) :
          ‖triPoint ℓ k.val+x k-triPoint ℓ p - triPoint ℓ (k.val-p)‖ ≤
            2*κ * ‖triPoint ℓ (k.val-p)‖ := by
        rw [show triPoint ℓ k.val+x k-triPoint ℓ p - triPoint ℓ (k.val-p) = x k
          by rw [Low.triPoint_sub' ℓ k.val p]; abel]
        exact (hx.2.1 k _ (Or.inl hj)).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      exact ⟨_,h₂ hv i,h₂ hw (σ i)⟩
  obtain ⟨b,hx,hy⟩ := h₁
  rw [hs] at hx
  exact (Finset.mem_filter.mp hi).2 (Subtype.ext
    (sub_left_inj.mp (Trial.step_rigid (by linarith : 2*κ ≤ 1/4) hl hp _ hx hy)))

def ref (ℓ : ℝ) (b : Plane) (S : Finset Site) (i : S) := b + triPoint ℓ i.val

lemma unlabel (hk : 0 < κ) (hk' : κ ≤ 1/200) (hl : 0 < ℓ)
    (b : Plane) (g : (S → Plane) → ℝ≥0∞)
    (hg : ∀ (σ : Equiv.Perm S) (x : S → Plane), g (x ∘ σ) = g x)
    {Λ : Set Plane} {Ω : Set Plane} (hΩ : ∀ᵐ x ∂volume, x ∈ Ω → x ∈ Λ)
    (hs : ∀ v ∈ safe κ ℓ T S, ∀ i, (ref ℓ b S + v) i ∈ Ω) :
    (∫⁻ v in safe κ ℓ T S, g (ref ℓ b S + v)) ≤
      (S.card.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x in {x : S → Plane | ∀ i, x i ∈ Λ}, g x := by
  let y := ref ℓ b S
  let A := fun σ : Equiv.Perm S => {x : S → Plane | x ∘ σ - y ∈ safe κ ℓ T S}
  have hm (σ : Equiv.Perm S) : MeasurableSet (A σ) :=
    ((show Measurable fun x : S → Plane => x ∘ σ from
      measurable_pi_iff.mpr fun i => measurable_pi_apply _).sub_const y) (safe_measurable _ _ _ _)
  have he (σ : Equiv.Perm S) : ∫⁻ x in A σ, g x = ∫⁻ v in safe κ ℓ T S, g (y+v) := by
    let E := MeasurableEquiv.piCongrLeft (fun _ : S => Plane) σ
    have hE := volume_measurePreserving_piCongrLeft (fun _ : S => Plane) σ
    have h₁ (x : S → Plane) : E x ∘ σ = x := funext fun i =>
      Equiv.piCongrLeft_apply_apply (P := fun _ : S => Plane) σ x i
    let L := (MeasurableEquiv.addLeft y).trans E
    have hL : MeasurePreserving L volume volume := hE.comp (measurePreserving_add_left _ _)
    have hpre : L ⁻¹' A σ = safe κ ℓ T S := by
      ext v; change E (y+v) ∘ σ - y ∈ safe κ ℓ T S ↔ _
      rw [h₁,add_sub_cancel_left]
    rw [← hL.setLIntegral_comp_preimage_emb L.measurableEmbedding g (A σ),hpre]
    refine lintegral_congr fun v => ?_
    change g (E (y+v)) = _
    rw [← hg σ,h₁]
  have hd : (↑(Finset.univ : Finset (Equiv.Perm S)) : Set (Equiv.Perm S)).PairwiseDisjoint A := by
    intro σ _ τ _ hστ
    refine disjoint_left.mpr fun x hx hx' => hστ ?_
    have h₁ := unique hk hk' hl (v := x ∘ σ - y) (w := x ∘ τ - y) (T := T) hx hx'
      (σ.trans τ.symm) (fun i => by
        simp only [Pi.sub_apply,Function.comp_apply,y,ref,Equiv.trans_apply,Equiv.apply_symm_apply]
        abel)
    apply Equiv.ext
    intro i
    exact τ.symm_apply_eq.mp (h₁ i)
  have hsub : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm S)), A σ) ≤ᵐ[volume]
      {x : S → Plane | ∀ i, x i ∈ Λ} := by
    have ha : ∀ᵐ x : S → Plane ∂volume, ∀ i, x i ∈ Ω → x i ∈ Λ :=
      ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae
        (μ := fun _ : S => (volume : Measure Plane)) (i := i)).eventually hΩ
    filter_upwards [ha] with x hx hx'
    obtain ⟨σ,_,hσ⟩ := mem_iUnion₂.mp hx'
    intro i
    apply hx i
    simpa only [add_sub_cancel,Function.comp_apply,Equiv.apply_symm_apply] using
      hs (x ∘ σ - ref ℓ b S) hσ (σ.symm i)
  have h₁ := lintegral_mono_set' (f := g) hsub
  rw [lintegral_biUnion_finset hd fun σ _ => hm σ] at h₁
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_coe,nsmul_eq_mul] at h₁
  rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le
    (Or.inl (by exact_mod_cast S.card.factorial_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _)),mul_comm]
  exact h₁

theorem insert_trial (hk : 0 < κ) (hk' : κ ≤ 1/200) (hl : 0 < ℓ) (hb : 0 < β)
    (b : Plane) (U : (S → Plane) → ℝ) (r : ℝ)
    (hU : ∀ (σ : Equiv.Perm S) (x : S → Plane), U (x ∘ σ) = U x)
    {Λ Ω : Set Plane} (hΩ : ∀ᵐ x ∂volume, x ∈ Ω → x ∈ Λ)
    (hs : ∀ v ∈ safe κ ℓ T S, ∀ i, (ref ℓ b S + v) i ∈ Ω)
    (he : ∀ v ∈ safe κ ℓ T S, U (ref ℓ b S + v) - r ≤ cost m n ℓ a D S v) :
    trial m n κ β ℓ a D T S ≤ (S.card.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ x in {x : S → Plane | ∀ i, x i ∈ Λ}, ee (-β * (U x - r)) := by
  refine le_trans ?_ (unlabel hk hk' hl b (fun x => ee (-β * (U x-r)))
    (fun σ x => by rw [hU]) hΩ hs)
  exact setLIntegral_mono' (safe_measurable _ _ _ _) fun v hv =>
    ee_mono (mul_le_mul_of_nonpos_left (he v hv) (neg_nonpos.mpr hb.le))

end LJ.Exp.Finite.Exact
