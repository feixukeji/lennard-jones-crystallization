import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! # First visits in a finite permutation

The time and the point of the first visit to a marked set constitute an
injective address. Both fields fit in a single machine-independent bound,
the size of the state space.
-/

open Function
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels

variable {α : Type} [Fintype α] {f : Equiv.Perm α} {P : α → Prop} {x y : α}

/-- Forward invariance is backward invariance on a finite set. -/
lemma back (f : Equiv.Perm α) (h : ∀ x, P x → P (f x)) : P (f x) → P x := by
  let g : Subtype P → Subtype P := fun u => ⟨f u.1, h _ u.2⟩
  have hi : Injective g := fun a b he => Subtype.ext (f.injective (congrArg Subtype.val he))
  intro hx
  obtain ⟨a, he⟩ := Finite.surjective_of_injective hi ⟨f x, hx⟩
  have e : a.1 = x := f.injective (congrArg Subtype.val he)
  exact e ▸ a.2

def Hits (f : Equiv.Perm α) (P : α → Prop) (x : α) := ∃ n : ℕ, P (f^[n] x)

lemma hits_iff (f : Equiv.Perm α) (P : α → Prop) (x : α) :
    Hits f P (f x) ↔ Hits f P x := by
  have h : ∀ x, ¬Hits f P x → ¬Hits f P (f x) := fun _ h ⟨n,hn⟩ =>
    h ⟨n+1, by rwa [iterate_succ_apply]⟩
  exact not_iff_not.mp ⟨back f h, h x⟩

def wait (f : Equiv.Perm α) (P : α → Prop) (x : α) : ℕ :=
  if h : ∃ n : ℕ, P (f^[n] x) then Nat.find h else 0

def dest (f : Equiv.Perm α) (P : α → Prop) (x : α) := f^[wait f P x] x

omit [Fintype α] in
lemma at_dest (h : Hits f P x) : P (dest f P x) := by
  unfold Hits at h
  rw [dest, wait, dite_eq_left h]
  exact Nat.find_spec h

omit [Fintype α] in
lemma wait_le {n : ℕ} (h : P (f^[n] x)) : wait f P x ≤ n := by
  have ht : ∃ n : ℕ, P (f^[n] x) := ⟨n,h⟩
  rw [wait, dite_eq_left ht]
  exact Nat.find_min' ht h

omit [Fintype α] in
lemma wait_zero (h : P x) (f : Equiv.Perm α) : wait f P x = 0 :=
  Nat.eq_zero_of_le_zero (wait_le (f := f) (n := 0) h)

omit [Fintype α] in
lemma dest_self (h : P x) (f : Equiv.Perm α) : dest f P x = x := by
  rw [dest, wait_zero h]; rfl

lemma advance (h : Hits f P x) (h0 : ¬P x) :
    wait f P x = wait f P (f x) + 1 ∧ dest f P x = dest f P (f x) := by
  have hh := at_dest h
  have hh' := at_dest ((hits_iff _ _ _).mpr h)
  unfold dest at hh hh'
  have e : wait f P x = wait f P (f x) + 1 := by
    apply le_antisymm
    · exact wait_le (by rwa [iterate_succ_apply])
    · cases he : wait f P x with
      | zero => rw [he] at hh; exact absurd hh h0
      | succ n =>
        rw [he, iterate_succ_apply] at hh
        exact Nat.succ_le_succ (wait_le hh)
  exact ⟨e, by rw [dest, e, iterate_succ_apply]; rfl⟩

lemma wait_bound (f : Equiv.Perm α) (P : α → Prop) (x : α) :
    wait f P x ≤ Fintype.card α := by
  by_cases hx : Hits f P x
  · let n := wait f P x
    have hi : Injective (fun i : Fin n => f^[i.val] x) := by
      have ne {i j : ℕ} (hj : j < n) (hij : i < j) (e : f^[i] x = f^[j] x) : False := by
        have h : P (f^[n-j+i] x) := by
          rw [iterate_add_apply, e, ← iterate_add_apply, Nat.sub_add_cancel hj.le]
          exact at_dest hx
        have : n ≤ n-j+i := wait_le h
        omega
      intro i j e
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact (ne j.isLt h e).elim
      · exact h
      · exact (ne i.isLt h e.symm).elim
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hi
  · unfold Hits at hx
    rw [wait, dite_eq_right hx]; omega

abbrev Clock (α : Type) [Fintype α] := Fin (Fintype.card α + 1)

def clock (f : Equiv.Perm α) (P : α → Prop) (x : α) : Clock α :=
  ⟨wait f P x, Nat.lt_succ_of_le (wait_bound f P x)⟩

omit [Fintype α] in
lemma wait_transfer {f' : Equiv.Perm α} {P' : α → Prop} (h : Hits f P x) (h' : Hits f' P' y)
    (he : wait f P x = wait f' P' y) : P x ↔ P' y := by
  constructor
  · intro hp
    have := at_dest h'
    rw [dest, ← he, wait_zero hp] at this; exact this
  · intro hp
    have := at_dest h
    rw [dest, he, wait_zero hp] at this; exact this

omit [Fintype α] in
lemma dest_inj (hw : wait f P x = wait f P y) (hd : dest f P x = dest f P y) : x = y := by
  rw [dest, dest, hw] at hd
  exact (f.injective.iterate _) hd

end LJ.Exp.Labels
