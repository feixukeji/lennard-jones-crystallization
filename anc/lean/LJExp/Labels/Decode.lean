import LJExp.Labels.Mesh

/-! # From first-return records to an ordering of the free sites

The change of flag coordinates commutes with the cyclic rotation at every
particle. Thus it descends to a permutation of particles. The permutation
fixes the given sites pointwise.
-/

open Function
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels
open LJ LJ.Local

variable {ι : Type} [Fintype ι] {K : ι → Prop} {g h : Mesh K} {τ R : ℝ} {x : ι → Plane}

abbrev Key (K : ι → Prop) := Flat.Data (anchored K)
def Mesh.key (g : Mesh K) : Key K := g.flat.data

lemma Mesh.conjugate (e : g.key = h.key) :
    ∃ u : Flip ι, (∀ z, K z.1 → u z = z) ∧ (∀ k z, u (turn k z) = turn k (u z)) ∧
      (∀ z, u (g.f z) = h.f (u z)) := by
  obtain ⟨u, hfix, hx, hy⟩ := Flat.decode (g := g.flat) (g' := h.flat) e
  change ∀ z, u (X g.f z) = X h.f (u z) at hx
  change ∀ z, u (Y g.f z) = Y h.f (u z) at hy
  have h0 (z) (hz : ¬ K z.1) : ¬ K (u z).1 := fun he => hz (by
    have he' : u z = z := u.injective (hfix _ he)
    rwa [← he'])
  let P (z) := u (turn 1 z) ≠ turn 1 (u z)
  have outside (z) (hz : P z) : ¬K z.1 :=
    fun hf => hz (by rw [hfix z hf, hfix _ (show anchored K (turn 1 z) from hf)])
  have fx (z) (hz : P z) : P (X g.f z) := by
    intro he
    apply hz
    apply (X h.f).injective
    have hz' := outside z hz
    rw [← hx, ← triangle_X (g.tri z (Or.inl hz')), hy, he, hx,
      triangle_X (h.tri _ (Or.inl (h0 z hz')))]
  have fy (z) (hz : P z) : P (Y g.f z) := by
    intro he
    apply hz
    apply (X h.f).injective
    rw [← hx, ← triangle_Y, he, hy, triangle_Y]
  have one (z) : u (turn 1 z) = turn 1 (u z) := not_not.mp (g.exit P outside fx fy z)
  have all (k : Fin 6) (z) : u (turn k z) = turn k (u z) := by
    have next {i j : Fin 6} (hh : u (turn i z) = turn i (u z)) (he : i+1 = j) :
        u (turn j z) = turn j (u z) := by
      rw [← he, ← turn_turn, one, hh, turn_turn]
    have h2 := next (one z) (by decide : (1:Fin 6)+1=2)
    have h3 := next h2 (by decide : (2:Fin 6)+1=3)
    have h4 := next h3 (by decide : (3:Fin 6)+1=4)
    have h5 := next h4 (by decide : (4:Fin 6)+1=5)
    fin_cases k
    · simp
    · exact one z
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  refine ⟨u,hfix,all,fun z => ?_⟩
  apply (turn 3).injective
  rw [← all]; exact hx z

def Fixes (K : ι → Prop) (σ : Equiv.Perm ι) := ∀ i, K i → σ i = i

omit [Fintype ι] in
lemma Fixes.iff {σ : Equiv.Perm ι} (hf : Fixes K σ) (i) : K (σ i) ↔ K i := by
  refine ⟨fun h => ?_, fun h => by rwa [hf _ h]⟩
  have he : σ i = i := σ.injective (hf _ h)
  rwa [← he]

theorem Mesh.relabel (e : g.key = h.key) (hx : Fits K h.f τ x) :
    ∃ σ : Equiv.Perm ι, Fixes K σ ∧ Fits K g.f τ (x ∘ σ) := by
  obtain ⟨u,hfix,ht,hf⟩ := g.conjugate e
  let s := fun i => (u (i,0)).1
  let r := fun i => (u (i,0)).2
  have hu (i k) : u (i,k) = (s i, k + r i) := by
    have h := ht k (i,0)
    simpa [turn, s, r, add_comm] using h
  have base (z) : (u z).1 = s z.1 := by obtain ⟨i,k⟩ := z; rw [hu]
  have hi : Injective s := by
    intro i j he
    have h : u (i,r j) = u (j,r i) := by rw [hu, hu, he, add_comm]
    exact congrArg Prod.fst (u.injective h)
  let σ := Equiv.ofBijective s ⟨hi,Finite.surjective_of_injective hi⟩
  have hs : Fixes K σ := fun i hi => congrArg Prod.fst (hfix (i,0) hi)
  have hn (i k) : σ (nb g.f i k) = nb h.f (σ i) (k + r i) := by
    have h := base (g.f (i,k))
    rw [hf,hu] at h
    exact h.symm
  refine ⟨σ,hs,fun i hi => ?_⟩
  have hact : active K h.f (σ i) := by
    rcases hi with h | ⟨j,k,hj,rfl⟩
    · exact Or.inl (mt (hs.iff i).mp h)
    · exact Or.inr ⟨σ j,k+r j,mt (hs.iff j).mp hj,(hn j k).symm⟩
  have h1 := ((hx _ hact).shift (r i)).map (y' := x ∘ σ) σ.symm σ.symm.bijective
    (by intro j k; simp)
  have he : (fun k => σ.symm (nb h.f (σ i) (k + r i))) = nb g.f i := by
    funext k; rw [← hn, σ.symm_apply_apply]
  rwa [he, σ.symm_apply_apply] at h1

/-- A finite dictionary: at a key with several possible meshes choose one,
independently of the particle positions. -/
def dictionary (K : ι → Prop) (d : Key K) : Option (Mesh K) :=
  if h : ∃ g : Mesh K, g.key = d then some h.choose else none

theorem graph_cover (ht : τ ≤ 1/50) (hR : 4 ≤ R) (x : ι → Plane) (hk : K = border τ R x) :
    ∃ d : Key K, ∃ g, dictionary K d = some g ∧
      ∃ σ : Equiv.Perm ι, Fixes K σ ∧ Fits K g.f τ (x ∘ σ) := by
  subst K
  obtain ⟨s⟩ := stars_of_border ht hR x
  have h : ∃ g : Mesh (border τ R x), g.key = s.mesh.key := ⟨s.mesh,rfl⟩
  exact ⟨s.mesh.key,h.choose,by rw [dictionary,dite_eq_left h],
    Mesh.relabel (g := h.choose) (h := s.mesh) h.choose_spec s.fits⟩

end LJ.Exp.Labels
