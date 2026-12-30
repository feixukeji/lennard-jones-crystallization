import LJExp.Deformation.Sampling

/-! # Transfer of Dirichlet energy to an auxiliary torus -/

open Finset Function
open scoped Classical
noncomputable section
namespace LJ.Exp.Deformation
open LJ Local Low Vibration

variable {I : Type} [Fintype I] [Nonempty I] {y u : I → Plane} {K : I → Prop}
  {M : ℕ} [NeZero M]

def cells (y : I → Plane) : Finset Site :=
  (Set.finite_iUnion fun i => finite_sites_ball mesh_pos (y i) aLJ aLJ_pos.le).toFinset

omit [Nonempty I] in
lemma mem_cells {d : Site} : d ∈ cells y ↔ ∃ i, ‖pos d-y i‖ ≤ aLJ := by
  simp only [cells,Set.Finite.mem_toFinset,Set.mem_iUnion,Set.mem_ofPred_eq]
  exact exists_congr fun _ => by rw [norm_sub_rev]; rfl

omit [Nonempty I] in
lemma approx_mem (y : I → Plane) (i : I) : approx y i ∈ cells y := by
  have h := approx_dist y i
  unfold meshSize at h
  exact mem_cells.mpr ⟨i,by rw [norm_sub_rev]; linarith [aLJ_pos]⟩

def room (y : I → Plane) (M : ℕ) :=
  ∀ i j, ‖y i-y j‖ + 2*aLJ ≤ meshSize * ((M:ℝ)/4)

omit [Nonempty I] [NeZero M] in
lemma room.dist (hr : room y M) {a b : Site} (ha : a ∈ cells y) (hb : b ∈ cells y) :
    ‖triPoint 1 (a-b)‖ ≤ (M:ℝ)/4 := by
  obtain ⟨i,hi⟩ := mem_cells.mp ha
  obtain ⟨j,hj⟩ := mem_cells.mp hb
  apply le_of_mul_le_mul_left _ mesh_pos
  rw [← Real.norm_of_nonneg mesh_pos.le,← norm_smul,← Local.triPoint_smul,Low.triPoint_sub',
    Real.norm_of_nonneg mesh_pos.le]
  change ‖pos a-pos b‖ ≤ meshSize * _
  rw [norm_sub_rev (pos b)] at hj
  linarith only [hi,hj,hr i j,norm_sub_le_norm_sub_add_norm_sub (pos a) (y i) (pos b),
    norm_sub_le_norm_sub_add_norm_sub (y i) (y j) (pos b)]

omit [Nonempty I] in
lemma room.inj (hr : room y M) : Set.InjOn (offset M) (cells y) := by
  let e := (cells y).equivFin.symm
  have h : Pinned.fits M (fun i => (e i).1) := fun i j => hr.dist (e j).2 (e i).2
  have h' := Pinned.addr_inj (Subtype.val_injective.comp e.injective) h
  intro a ha b hb hab
  have eq : e.symm ⟨a,ha⟩ = e.symm ⟨b,hb⟩ := by
    apply h'
    simp only [Pinned.addr,Function.comp_apply,e.apply_symm_apply,hab]
  exact congrArg Subtype.val (e.symm.injective eq)

def spread (M : ℕ) (y u : I → Plane) (j : Tor M) :=
  if h : ∃ d ∈ cells y, offset M d = j then sample y u h.choose else 0

lemma spread_at (hr : room y M) {d : Site} (hd : d ∈ cells y) :
    spread M y u (offset M d) = sample y u d := by
  have h : ∃ p ∈ cells y, offset M p = offset M d := ⟨d,hd,rfl⟩
  rw [spread,dite_eq_left h,hr.inj h.choose_spec.1 hd h.choose_spec.2]

omit [NeZero M] in
lemma spread_support {i : Tor M} (h : spread M y u i ≠ 0) :
    ∃ d ∈ cells y, offset M d = i ∧ sample y u d ≠ 0 := by
  unfold spread at h
  split at h
  · rename_i ht
    exact ⟨_,ht.choose_spec.1,ht.choose_spec.2,h⟩
  contradiction

omit [NeZero M] in
lemma offset_add (M : ℕ) (d v : Site) :
    offset M (d+v) = offset M d + offset M v := by
  ext <;> simp [offset]

omit [NeZero M] in
lemma spread_pairs (h : Buffered K y) (hu : Labels.Locked K u)
    {v : Site} (hv : ‖triPoint 1 v‖ = 1) {i : Tor M}
    (hd : diff (spread M y u) v i ≠ 0) :
    ∃ d ∈ cells y, d+v ∈ cells y ∧ offset M d = i := by
  have step (a : Site) : ‖pos (a+v)-pos a‖ = meshSize := by
    unfold pos
    rw [← triPoint_sub',add_sub_cancel_left,Local.triPoint_smul meshSize,norm_smul,hv,
      Real.norm_of_nonneg mesh_pos.le,mul_one]
  by_cases hi : spread M y u i = 0
  · have hj : spread M y u (i+offset M v) ≠ 0 := by
      intro e; apply hd; rw [diff,e,hi,sub_zero]
    obtain ⟨b,hb,he,hs⟩ := spread_support hj
    refine ⟨b-v,?_,by simpa using hb,?_⟩
    · refine mem_cells.mpr ⟨nearest y (pos b),
        (norm_sub_le_norm_sub_add_norm_sub _ (pos b) _).trans ?_⟩
      have h₁ := step (b-v)
      rw [sub_add_cancel,norm_sub_rev] at h₁
      unfold meshSize at h₁
      linarith [sample_support h hu hs,aLJ_pos]
    · exact add_right_cancel (by rw [← offset_add,sub_add_cancel,he])
  obtain ⟨a,ha,he,hs⟩ := spread_support hi
  refine ⟨a,ha,mem_cells.mpr ⟨nearest y (pos a),
    (norm_sub_le_norm_sub_add_norm_sub _ (pos a) _).trans ?_⟩,he⟩
  have h₁ := step a
  unfold meshSize at h₁
  linarith [sample_support h hu hs,aLJ_pos]

def overlap := (1+2*aLJ/meshSize)^2

lemma overlap_nonneg : 0 ≤ overlap := sq_nonneg _

lemma fiber_size (y : I → Plane) (i : I) :
    ((cells y |>.filter fun d => nearest y (pos d) = i).card : ℝ) ≤ overlap := by
  apply Local.card_le_disc mesh_pos aLJ_pos.le _ pos _ (y i)
  · intro d hd
    obtain ⟨hd,he⟩ := mem_filter.mp hd
    obtain ⟨j,hj⟩ := mem_cells.mp hd
    rw [← he]
    exact (nearest_le y _ j).trans hj
  · intro a _ b _ hab
    rw [pos,pos,← triPoint_sub']
    exact norm_triPoint_pos mesh_pos (sub_ne_zero.mpr hab)

lemma spread_gradient (hr : room y M) (h : Buffered K y) (hu : Labels.Locked K u) :
    gradSq (spread M y u) ≤ 2*overlap*shortSq y u := by
  let F := fun i => ∑ j, short y u i j
  have hF (i) : 0 ≤ F i := sum_nonneg fun _ _ => short_nn _ _ _ _
  have h₀ : ∑ d ∈ cells y, F (nearest y (pos d)) ≤ overlap*shortSq y u := by
    rw [← sum_fiberwise_of_maps_to (t := univ) (g := fun d => nearest y (pos d))
      (fun _ _ => mem_univ _),shortSq,mul_sum]
    refine sum_le_sum fun i _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (fiber_size y i) (hF i))
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hd => le_of_eq (congrArg F (mem_filter.mp hd).2)
  have h₁ (v : Site) (hv : ‖triPoint 1 v‖ = 1) :
      ∑ i, ‖diff (spread M y u) v i‖^2 ≤ overlap*shortSq y u := by
    let s := univ.filter fun i => diff (spread M y u) v i ≠ 0
    have ex (i) (hi : i ∈ s) := spread_pairs h hu hv (mem_filter.mp hi).2
    choose! d hd hvd he using ex
    have hin : Set.InjOn d s := fun i hi j hj hij =>
      (he i hi).symm.trans ((congrArg (offset M) hij).trans (he j hj))
    rw [← sum_subset (show s ⊆ univ from filter_subset _ _) (by
      intro i _ hi
      have e : diff (spread M y u) v i = 0 := by simpa [s] using hi
      simp [e])]
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (show s.image d ⊆ cells y from
      by rintro _ ha; obtain ⟨i,hi,rfl⟩ := mem_image.mp ha; exact hd i hi)
      (fun a _ _ => hF (nearest y (pos a)))).trans h₀)
    rw [sum_image hin]
    refine sum_le_sum fun i hi => ?_
    have e : diff (spread M y u) v i = sample y u (d i+v) - sample y u (d i) := by
      conv_lhs => rw [diff,← he i hi,← offset_add,spread_at hr (hvd i hi),spread_at hr (hd i hi)]
    have hn : sample y u (d i) ≠ sample y u (d i+v) :=
      fun eq => (mem_filter.mp hi).2 (e.trans (sub_eq_zero.mpr eq.symm))
    have dist : ‖pos (d i) - pos (d i+v)‖ ≤ meshSize := by
      rw [norm_sub_rev,pos,pos,← triPoint_sub',add_sub_cancel_left,Local.triPoint_smul meshSize,
        norm_smul,hv,Real.norm_of_nonneg mesh_pos.le,mul_one]
    have edge := (sample_pair h hu hn dist).2
    refine le_trans ?_ (single_le_sum (f := short y u (nearest y (pos (d i))))
      (fun _ _ => short_nn _ _ _ _) (mem_univ (nearest y (pos (d i+v)))))
    rw [short,ite_eq_left edge,e]
    exact le_rfl
  rw [gradSq,mul_assoc,two_mul]
  exact add_le_add (h₁ _ (Exp.Finite.norm_unit _ rfl)) (h₁ _ (Exp.Finite.norm_unit _ rfl))

end LJ.Exp.Deformation
