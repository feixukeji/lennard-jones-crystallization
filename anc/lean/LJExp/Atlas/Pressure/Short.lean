import LJExp.Atlas.Pressure.Square

/-! # Coercivity on a common square after discarding long forces -/

open Filter Finset
open scoped Classical
noncomputable section
namespace LJ.Exp.Atlas.Pressure
open LJ Vibration Deformation
open LJ.Low (Site)

variable {M L N : ℕ} [NeZero M] {m n tp c ε ℓ : ℝ}

def spring (m n ℓ ε : ℝ) (v : NZ) (d : Plane) :=
  Q m n ℓ v d - ε * (Vibration.wt n v * ‖d‖^2)

def partForm (m n ℓ ε : ℝ) (N : ℕ) (u : Tor M → Plane) :=
  ∑ v ∈ cut N, ∑ i, spring m n ℓ ε v (diff u v.1 i)

lemma wide_form_short (hn : 2 < n) (hm : n < m) (htp : 1 < tp) :
    ∃ η c ε : ℝ, 0 < η ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, N ≤ M → ∀ [NeZero M],
      ∀ t ∈ Set.Icc (1-η) tp, ∀ u : Tor M → Plane,
        c * gradSq u ≤ partForm m n (ell m n t) ε N u := by
  obtain ⟨η,b,hη,hη',hb,hgap⟩ := uniform_gap hn hm htp
  let a := ell m n tp
  have ha : 0 < a := ell_pos hn hm (one_pos.trans htp)
  have hQ := sizeQ_nonneg hn hm a
  have hw := weightSum_nonneg n
  let e := b/4/(weightSum n+1)
  have he : 0 < e := by unfold e; positivity
  have he' : e * weightSum n ≤ b/4 := by
    unfold e; rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; linarith
  refine ⟨η,b/2,e,hη,half_pos hb,he,?_⟩
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hgap
  filter_upwards [eventually_ge_atTop N₀,tail_small hn (2 * sizeQ m n a)
    (show 0 < b/8 by positivity)] with N hN ht M hM
  intro inst t ht' u
  let ℓ := ell m n t
  have hℓ : a ≤ ℓ := ell_lower hn hm (by linarith [ht'.1]) ht'.2
  have h₁ : b*gradSq u ≤ form m n ℓ u :=
    hN₀ M (hN.trans hM) u t ht'
  have h₂ := Pinned.omitted_bound (M := M) (R := N) hn hQ
    (D := fun v _ => v ∉ cut N) (fun _ _ h => h) u
    (f := fun v i => Q m n ℓ v (diff u v.1 i))
    (fun v i => ((le_abs_self _).trans (abs_Q hn hm (ha.trans_le hℓ) v _)).trans
      ((mul_le_mul_of_nonneg_right (sizeQ_mono hn hm ha hℓ)
        (mul_nonneg (wt_pos n v).le (sq_nonneg _))).trans_eq (mul_assoc ..).symm))
  have hg := gradSq_nonneg u
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right ht hg)
  have e₁ : ∑ v ∈ cut M, ∑ i, (if v ∉ cut N then Q m n ℓ v (diff u v.1 i) else 0) =
      form m n ℓ u - ∑ v ∈ cut N, ∑ i, Q m n ℓ v (diff u v.1 i) := by
    have hsub : cut N ⊆ cut M := fun _ hv => mem_cut.mpr ((mem_cut.mp hv).trans (by gcongr))
    rw [form,← sum_sdiff_eq_sub hsub,sdiff_eq_filter, sum_filter]
    exact sum_congr rfl fun v _ => by split <;> simp
  have h₅ : 1/2 * (form m n ℓ u - ∑ v ∈ cut N, ∑ i, Q m n ℓ v (diff u v.1 i)) ≤
      b/8 * gradSq u := by
    rw [← e₁]
    refine le_trans (le_of_eq ?_) h₃
    exact congrArg ((1/2:ℝ) * ·) (sum_congr rfl fun v _ =>
      sum_congr rfl fun i _ => by by_cases hv : v ∈ cut N <;> simp [hv])
  have h₄ := (mul_le_mul_of_nonneg_left (weighted_le hn (cut N) u) he.le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he' hg :
      e * (weightSum n * gradSq u) ≤ b/4*gradSq u)
  change _ ≤ partForm m n ℓ e N u
  simp only [← mul_sum] at h₄
  simp only [partForm,spring,sum_sub_distrib,← mul_sum]
  linarith only [h₁,h₅,h₄]

lemma form_short (hn : 2 < n) (hm : n < m) (htp : 1 < tp) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, N ≤ M → ∀ [NeZero M],
      ∀ t ∈ Set.Icc 1 tp, ∀ u : Tor M → Plane,
        c * gradSq u ≤ partForm m n (ell m n t) ε N u := by
  obtain ⟨η,c,ε,hη,hc,he,h⟩ := wide_form_short hn hm htp
  refine ⟨c,ε,hc,he,?_⟩
  filter_upwards [h] with N hN M hM
  intro inst t ht
  exact hN M hM t ⟨by linarith [ht.1],ht.2⟩

def embed (hM : 16*(3*L) ≤ M) (A : Site → Plane) :=
  (torChart hM).put (restrict (3*L) A)

lemma embed_at (hM : 16*(3*L) ≤ M) (A : Site → Plane) {a : Site} (ha : a ∈ Gap.box (3*L)) :
    embed hM A (offset M a) = A a := (torChart hM).put_at _ ⟨a,ha⟩

lemma embed_out (hM : 16*(3*L) ≤ M) {A : Site → Plane} (ha : supported L A)
    {i : Tor M} (hi : embed hM A i ≠ 0) : ∃ a ∈ Gap.box L, offset M a = i := by
  obtain ⟨a,h,e⟩ := put_support (E := torChart hM) ha hi
  exact ⟨a.1,h,e⟩

lemma common_form (m n ℓ ε : ℝ) (hM : 16*(3*L) ≤ M) (hN : N ≤ L)
    {A : Site → Plane} (ha : supported L A) :
    partForm m n ℓ ε N (embed hM A) =
    ∑ a : Square (2*L), ∑ v ∈ cut N, spring m n ℓ ε v (A (a.1+v.1)-A a.1) := by
  let u := embed hM A
  have h₂ : 16*(2*L) ≤ M := by omega
  rw [partForm,sum_comm]
  symm
  refine Fintype.sum_of_injective (fun a : Square (2*L) => offset M a.1) (offset_inj h₂) _ _ ?_ ?_
  · intro i hi
    have hz : u i = 0 := by
      by_contra h
      obtain ⟨a,ha,h⟩ := embed_out hM ha h
      exact hi ⟨⟨a,mono_box (by omega : L ≤ 2*L) ha⟩,h⟩
    refine sum_eq_zero fun v hv => ?_
    have hv' : v.1 ∈ Gap.box L := mono_box hN (Gap.box_cut hv)
    have hj : u (i+offset M v.1) = 0 := by
      by_contra h
      obtain ⟨a,ha,h⟩ := embed_out hM ha h
      refine hi ⟨⟨a-v.1,sub_box ha hv'⟩,?_⟩
      apply add_right_cancel (b := offset M v.1)
      change offset M (a-v.1) + _ = _
      rw [← offset_add,sub_add_cancel,h]
    change spring _ _ _ _ _ (u _ - u _) = 0
    rw [hj,hz,sub_zero]
    simp [spring,Q,Low.bf_eq]
  intro a
  refine sum_congr rfl fun v hv => ?_
  have hv' : v.1 ∈ Gap.box L := mono_box hN (Gap.box_cut hv)
  rw [diff,← offset_add,embed_at hM _ (outer_box a.2 hv'),embed_at hM _ (mono_box (by omega) a.2)]

set_option maxHeartbeats 600000 in
lemma embed_G (hM : 16*(3*L) ≤ M) (hL : 1 ≤ L) (A : Site → Plane) {S : Finset Site}
    (hs : S ⊆ Gap.box (2*L)) : G S A ≤ gradSq (embed hM A) := by
  let u := embed hM A
  have hi : Set.InjOn (offset M) S := by
    intro a ha b hb h
    have h₂ : 16*(2*L) ≤ M := by omega
    have he : (⟨a,hs ha⟩ : Square (2*L)) = ⟨b,hs hb⟩ := offset_inj h₂ h
    exact congrArg Subtype.val he
  have hd (a : Site) (ha : a ∈ S) (k : Fin 6) :
      diff u (Local.eu k) (offset M a) = A (a+Local.eu k)-A a := by
    rw [diff,← offset_add]
    unfold u
    rw [embed_at hM _ (outer_box (hs ha) (Gap.box_unit hL k)),embed_at hM _ (mono_box (by omega) (hs ha))]
  rw [gradSq,← sum_add_distrib]
  refine sum_le_sum_of_injOn _ hi (subset_univ _) ?_ (fun _ _ _ => by positivity)
  intro a ha
  have h₁ := hd a ha 0
  have h₂ := hd a ha 1
  change diff u (1,0) _ = A (a+(1,0))-A a at h₁
  change diff u (0,1) _ = A (a+(0,1))-A a at h₂
  change _ ≤ ‖diff u _ _‖^2 + ‖diff u _ _‖^2
  rw [h₁,h₂]; exact le_rfl

end LJ.Exp.Atlas.Pressure
