import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Nat.Log

/-! # Binary fields and self-delimiting lists -/

open Function InformationTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels

abbrev Bits := List Bool
def width (n : ℕ) := n.log2 + 1
lemma fits_width (n : ℕ) : n < 2 ^ width n := Nat.lt_log2_self

variable {A : Type} [Fintype A] {n : ℕ}

def block (h : Fintype.card A ≤ 2^n) (a : A) : Bits :=
  let e : A ↪ (Fin n → Bool) := (Embedding.nonempty_of_card_le (by simpa using h)).some
  List.ofFn (e a)

@[simp] lemma block_length (h : Fintype.card A ≤ 2^n) (a : A) : (block h a).length = n :=
  List.length_ofFn

lemma read_block {h : Fintype.card A ≤ 2^n} {a b : A} {s t : Bits}
    (he : block h a ++ s = block h b ++ t) : a = b ∧ s = t := by
  obtain ⟨h1,h2⟩ := List.append_inj he (by simp)
  exact ⟨Embedding.injective _ (List.ofFn_injective h1),h2⟩

def stream (h : Fintype.card A ≤ 2^n) : List A → Bits
  | [] => [false]
  | a::w => true :: (block h a ++ stream h w)

@[simp] lemma stream_length (h : Fintype.card A ≤ 2^n) (w : List A) :
    (stream h w).length = w.length * (n+1) + 1 := by
  induction w with
  | nil => simp [stream]
  | cons a w ih => simp only [stream, List.length_cons, List.length_append, block_length, ih,
      Nat.add_mul, one_mul]; omega

lemma read_stream {h : Fintype.card A ≤ 2^n} {a b : List A} {s t : Bits}
    (he : stream h a ++ s = stream h b ++ t) : a = b ∧ s = t := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [stream]
  | cons a w ih =>
    cases b with
    | nil => simp [stream] at he
    | cons b v =>
      simp only [stream,List.cons_append,List.append_assoc,List.cons.injEq,true_and] at he
      obtain ⟨rfl,h2⟩ := read_block he
      obtain ⟨rfl,rfl⟩ := ih h2
      exact ⟨rfl,rfl⟩

def unary : ℕ → Bits
  | 0 => [false]
  | n+1 => true :: unary n

@[simp] lemma unary_length (n) : (unary n).length = n+1 := by
  induction n <;> simp_all [unary]

lemma read_unary {m n : ℕ} {s t : Bits} (he : unary m ++ s = unary n ++ t) :
    m = n ∧ s = t := by
  induction m generalizing n with
  | zero => cases n <;> simp_all [unary]
  | succ m ih =>
    cases n with
    | zero => simp [unary] at he
    | succ n =>
      simp only [unary,List.cons_append,List.cons.injEq,true_and] at he
      exact ⟨congrArg Nat.succ (ih he).1,(ih he).2⟩

lemma binary_size (n : ℕ) : Fintype.card (Fin (2^n)) ≤ 2^n := by simp

def countBits (l : ℕ) : Bits :=
  unary (width l) ++ block (binary_size (width l)) ⟨l,fits_width l⟩

@[simp] lemma count_length (l : ℕ) : (countBits l).length = 2*width l+1 := by
  simp [countBits]; omega

lemma read_count {l l' : ℕ} {s t : Bits} (he : countBits l ++ s = countBits l' ++ t) :
    l = l' ∧ s = t := by
  simp only [countBits,List.append_assoc] at he
  obtain ⟨h1,h2⟩ := read_unary he
  have aux {m n : ℕ} (a : Fin (2^m)) (b : Fin (2^n)) (h : m = n)
      (e : block (binary_size m) a ++ s = block (binary_size n) b ++ t) :
      a.val = b.val ∧ s = t := by
    subst n
    exact ⟨congrArg Fin.val (read_block e).1,(read_block e).2⟩
  exact aux _ _ h1 h2

end LJ.Exp.Labels
