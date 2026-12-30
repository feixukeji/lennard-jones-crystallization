import LJExp.Deformation.Stress

/-! # The upper comparison on a deformed region of the torus

There is no smallness condition on the total gradient, the displacement
amplitudes, or the number of holes. The base vectors must be close to the
ideal bonds in one common frame. Only relative increments on occupied
bonds with a free end are tested.
-/

open Filter Set MeasureTheory
noncomputable section
namespace LJ.Exp.Deformation
open LJ Vibration Pinned

variable {M R : ℕ} [NeZero M] {m n κ β ℓ A B c δ D tp : ℝ} {χ : ℝ → ℝ}
  {P Q : Tor M → Prop} [DecidablePred P] {p : Tor M → Plane}

private lemma gap (hp : ∀ i, P i → Q i) (hf : collar P Q R)
    (hn : 2 < n) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hr : tail n R * (2*B) ≤ c) (hr' : tail n R * (2*D) ≤ c)
    (hw : BondBound m n χ κ β ℓ B) (hw' : secondBound m n χ κ β ℓ D)
    (h₀ : ∀ u, 3*c * gradSq u ≤ Kper m n χ κ β ℓ M u)
    (hs : ∀ u v : Tor M → Plane, 3*c * gradSq v ≤
      Kper m n χ κ β ℓ M (u+v) + Kper m n χ κ β ℓ M (u-v) - 2*Kper m n χ κ β ℓ M u)
    (hA : 0 ≤ A) (he : A * weightSum n ≤ c)
    (hg : ∀ v ∈ cut M, ∀ i, P i ∨ P (i+offset M v.1) →
      Control (change m n χ κ β ℓ Q p v i) (A * Vibration.wt n v))
    (x y : Field P) :
    let J := shiftedEnergy m n χ κ β ℓ P Q p
    c*gradSq (extend P y) ≤ J y ∧ c*gradSq (extend P y) ≤ J (x+y) + J (x-y) - 2*J x := by
  intro J
  have hd := holes_distant P Q hp hf
  let u := extend P x
  let v := extend P y
  have h₁ := (deleted_le hn hB hd hw v).trans (mul_le_mul_of_nonneg_right hr (gradSq_nonneg v))
  have h₂ := (deleted_second hn hD hd hw' u v).trans
    (mul_le_mul_of_nonneg_right hr' (gradSq_nonneg v))
  obtain ⟨a,b⟩ := total_bounds hn hA hg (change_zero _ _ _ _ _ _ _ _) x y
  have h₃ := mul_le_mul_of_nonneg_right he (gradSq_nonneg v)
  have h₄ := hs u v
  have h₅ := h₀ v
  simp only [J,shifted_eq hp,cutEnergy,extend_add,extend_sub]
  simp only [u,v,extend_add,extend_sub] at a b h₁ h₂ h₃ h₄ h₅
  constructor
  · linarith only [h₁,h₃,h₅,(abs_le.mp a).1]
  · linarith only [h₂,h₃,h₄,(abs_le.mp b).1]

private lemma face_bound (hp : ∀ i, P i → Q i)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hw : BondBound m n χ κ β ℓ B)
    (hg : ∀ v ∈ cut M, ∀ i, P i ∨ P (i+offset M v.1) →
      Control (change m n χ κ β ℓ Q p v i) (A * Vibration.wt n v))
    (x : Field P) :
    Kper m n χ κ β ℓ M (extend P x) + inside m n χ κ β ℓ P p x ≤
      shiftedEnergy m n χ κ β ℓ P Q p x + face P n (B+A) x := by
  have h₁ := inside_face hp hA hg x
  have h₂ := deleted_face P (holes_exterior P Q) hB hw x
  have h₃ : face P n (B+A) x = face P n B x + face P n A x := by
    simp only [face,add_mul,Finset.sum_add_distrib]
  rw [shifted_eq hp,cutEnergy,h₃]
  linarith only [h₁,h₂]

def price (A B c δ n : ℝ) :=
  10*(B+A*δ)*weightSum n + 5000 +
    2*(stepSize n c)⁻¹ * (A^2 * weightSum n) + 128*A*weightSum n

private lemma price_pos (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (hd : 0 < δ) (n : ℝ) :
    0 < price A B c δ n := by
  have := weightSum_nonneg n
  have := stepSize_pos n hc
  unfold price; positivity

private lemma price_le (hn : 2 < n) (hA : 0 < A) (hB : 0 < B) (hc : 0 < c)
    (hd : 0 < δ) (P : Tor M → Prop) [DecidablePred P] (p : Tor M → Plane) :
    10*(B+A*δ)*crossing P n + 5000*count P/(M:ℝ)^2 +
      2*(stepSize n c)⁻¹ * squareCost n (sigma A p) + 2*squareCost n (tau A P p) ≤
      price A B c δ n * (boundary P + gradSq p + pinCost P p + count P/(M:ℝ)^2) := by
  let S := boundary P + gradSq p + pinCost P p + count P/(M:ℝ)^2
  have h₀ : 0 ≤ pinCost P p := Finset.sum_nonneg fun _ _ => by split <;> positivity
  have h₁ : 0 ≤ boundary P := gradSq_nonneg _
  have h₂ := gradSq_nonneg p
  have h₃ : 0 ≤ count P/(M:ℝ)^2 := by unfold count; positivity
  have h₄ := weightSum_nonneg n
  have h₅ := stepSize_pos n hc
  have h₆ := (crossing_le P hn).trans (mul_le_mul_of_nonneg_left
    (show boundary P ≤ S by unfold S; linarith) h₄)
  have h₇ := (sigma_cost hn p A).trans (mul_le_mul_of_nonneg_left
    (show gradSq p ≤ S by unfold S; linarith) (by positivity))
  have h₈ := (tau_cost hn hA P p).trans (mul_le_mul_of_nonneg_left
    (show 2*gradSq p + 16*pinCost P p + boundary P ≤ 16*S by unfold S; linarith) (by positivity))
  change _ ≤ price A B c δ n * S
  rw [price,mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left h₆ (show 0 ≤ 10*(B+A*δ) by positivity),
    mul_le_mul_of_nonneg_left h₇ (show 0 ≤ 2*(stepSize n c)⁻¹ by positivity),
    h₈,show count P/(M:ℝ)^2 ≤ S by unfold S; linarith]

set_option maxHeartbeats 900000 in
theorem shifted_upper (hn : 2 < n) (hm : n < m) (hχ : IsCutoff χ) (htp : 1 < tp) :
    ∃ κ₀ η : ℝ, 0 < κ₀ ∧ 0 < η ∧ η ≤ 1/2 ∧ ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ R : ℕ, 4 ≤ R ∧
      ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] {β t : ℝ}, 0 < β → t ∈ Icc (1-η) tp →
      ∀ (P Q : Tor M → Prop) [DecidablePred P] [Nonempty (Subtype (outside P))],
        (∀ i, P i → Q i) → collar P Q R → ∀ p : Tor M → Plane, smallOn P Q p δ →
        ∃ L : Field P →L[ℝ] ℝ,
          (∫⁻ x, ee (-(shiftedEnergy m n χ κ β (ell m n t) P Q p x + L x))) ≤
            ee (count P * free m n χ κ β (ell m n t) M +
              C * (boundary P + gradSq p + pinCost P p + count P / (M:ℝ)^2) * Pinned.H M) := by
  obtain ⟨k₁,e₁,c₁,_,hk₁,hk',he₁,he',hc₁,-,h₁⟩ := torus_coercive hn hm hχ htp
  obtain ⟨k₂,e₂,c₂,_,hk₂,-,he₂,-,hc₂,-,h₂⟩ := torus_strong hn hm hχ htp
  have ha := ell_pos hn hm (one_pos.trans htp)
  obtain ⟨B,hB,hW⟩ := bond_upper hn hm hχ ha
  obtain ⟨k₃,D,hk₃,hD,hD'⟩ := uniform_second hn hm hχ ha
  refine ⟨min k₁ (min k₂ k₃),min e₁ e₂,lt_min hk₁ (lt_min hk₂ hk₃),
    lt_min he₁ he₂,(min_le_left _ _).trans he',?_⟩
  intro κ hk hk₀
  obtain ⟨hk₁',hk₂',hk₃'⟩ := (and_congr_right fun _ => le_min_iff).mp (le_min_iff.mp hk₀)
  have hk₈ := hk₁'.trans hk'
  obtain ⟨A,hA,hF⟩ := bond_response hn hm hχ hk hk₈ ha
  let c := min c₁ c₂ / 3
  have hc : 0 < c := by unfold c; positivity
  have hw := weightSum_nonneg n
  let δ := min (ell m n tp / 2) (c/8/(A*(weightSum n+1)))
  have hd : 0 < δ := by unfold δ; positivity
  have he : A*δ*weightSum n ≤ c/8 := by
    have e := (le_div_iff₀ (by positivity : 0 < A*(weightSum n+1))).mp
      (show δ ≤ c/8/(A*(weightSum n+1)) from min_le_right _ _)
    linarith only [e,mul_pos hd hA]
  obtain ⟨R,hR,hr,hr'⟩ := ((eventually_ge_atTop 4).and
    ((tail_small hn (2*B) hc).and (tail_small hn (2*D) hc))).exists
  refine ⟨price A B c δ n * factor c,δ,mul_pos (price_pos hA hB hc hd n) (factor_pos hc),
    hd,R,hR,?_⟩
  filter_upwards [h₁,h₂] with M hK hS
  intro inst β t hb ht P Q dec pin hp hf p sm
  let ℓ := ell m n t
  have ht₁ : t ∈ Icc (1-e₁) tp := ⟨(sub_le_sub_left (min_le_left _ _) _).trans ht.1,ht.2⟩
  have ht₂ : t ∈ Icc (1-e₂) tp := ⟨(sub_le_sub_left (min_le_right _ _) _).trans ht.1,ht.2⟩
  have hl := ell_lower hn hm (by linarith [ht₁.1]) ht.2
  have hl' : 0 < ℓ := ha.trans_le hl
  have hδ : δ ≤ ℓ/2 := (min_le_left _ _).trans (by unfold ℓ; gcongr)
  have h₃ : 3*c ≤ c₁ := by unfold c; linarith [min_le_left c₁ c₂]
  have h₄ : 3*c ≤ c₂ := by unfold c; linarith [min_le_right c₁ c₂]
  have lo (u : Tor M → Plane) := (mul_le_mul_of_nonneg_right h₃ (gradSq_nonneg u)).trans
    (hK hk hk₁' hb ht₁ u).1
  have st (u v : Tor M → Plane) := (mul_le_mul_of_nonneg_right h₄ (gradSq_nonneg v)).trans
    (hS hk hk₂' hb ht₂ u v).1
  have st' (u v : Tor M → Plane) :=
    (mul_le_mul_of_nonneg_right (by linarith : c ≤ 3*c) (gradSq_nonneg v)).trans (st u v)
  have ht' := torus_moments hc st' (continuous_Kper m n hχ hk hk₈ hb hl' M)
    (fun u => (mul_nonneg (by positivity) (gradSq_nonneg u)).trans (lo u))
  choose L hL using hF (β := β) hb hl
  have control (v a h) := (hL v a h).1
  have inside' := inside_small hp sm
  have hI := inside_control hA hd hδ inside' control
  have hJ := change_control hA hd hδ sm control
  have w := hW hk hk₈ hb hl
  have w' : BondBound m n χ κ β ℓ (B+A*δ) := fun v x => (w v x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_pos hA hd).le) (wt_pos _ _).le) (sq_nonneg _))
  have hgap := gap hp hf hn hB.le hD.le hr hr' w (hD' hk hk₃' hb hl) lo st
    (mul_pos hA hd).le (he.trans (by linarith)) hJ
  have cj : Continuous (shiftedEnergy m n χ κ β ℓ P Q p) := by
    simp_rw [funext (shifted_eq hp p m n χ κ β ℓ)]
    exact (cut_continuous m n hχ hk hk₈ hb hl' P _).add
      (total_cont fun v hv i hi => (hJ v hv i hi).cont)
  have ci : Continuous (inside m n χ κ β ℓ P p) :=
    total_cont (P := P) fun v hv i _ => (hI v hv i).1.cont
  obtain ⟨b,hb'⟩ := stress_cut P hn hc (by positivity) w' st' ht' cj ci
    (fun x => (hgap x x).1) (fun x y => (hgap x y).2)
    (face_bound hp (mul_pos hA hd).le hB.le w hJ) (sigma A p) (tau A P p)
    (by simp only [Function.comp_def,inside_take]
        exact total_integrable ht' (mul_pos hA hd).le (fun v hv i => (hI v hv i).1))
    (by intro x y; rw [inside_take,inside_take]; exact oscillation hn hA hd he hI x y)
    _ _ (stress_estimate hA hl' hδ inside' L hL)
  refine ⟨b,hb'.trans (ee_mono (add_le_add le_rfl ?_))⟩
  exact (mul_le_mul_of_nonneg_right (price_le hn hA hB hc hd P p)
    (mul_nonneg (factor_pos hc).le (zero_le_one.trans (H_one M)))).trans_eq (by ring)

end LJ.Exp.Deformation
