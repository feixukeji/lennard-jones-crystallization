import LJExp.Labels.Binary
import LJExp.Labels.Records

/-! # The binary word

The first field gives the number of free particles. The failure bits
determine the domain of the next field. Each training entry refers only
to a free particle. No upper bound on the total number of particles is
needed to read the word.
-/

open Function InformationTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels

variable {ι : Type} [Fintype ι] {K : ι → Prop}

def kCount (K : ι → Prop) := Fintype.card (Subtype K)
def lCount (K : ι → Prop) := Fintype.card {i // ¬K i}
def gCount (m : Marks K) := Fintype.card (Passing m)

lemma counts (K : ι → Prop) : kCount K + lCount K = Fintype.card ι := by
  unfold kCount lCount
  rw [Fintype.card_subtype_compl]
  exact Nat.add_sub_of_le (Fintype.card_subtype_le _)

lemma mark_size (K : ι → Prop) : Fintype.card (Marks K) ≤ 2^(2 * kCount K) := by
  simp only [Marks,kCount,Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,pow_mul]
  exact le_rfl

def room (n : ℕ) := width (6*n+1)

lemma records_size (m : Marks K) :
    Fintype.card (Records m) ≤ 2^(30 * room (Fintype.card ι) * gCount m) := by
  let b := 2^room (Fintype.card ι)
  have ht : Fintype.card (Flag ι) + 1 ≤ b := by
    rw [Fintype.card_prod,Fintype.card_fin,mul_comm]
    exact (fits_width _).le
  have hf : Fintype.card (Flag ι) ≤ b := (Nat.le_succ _).trans ht
  have hs : Fintype.card (Fields ι) ≤ b^5 := by
    simp only [Fields,Clock,Fintype.card_prod,Fintype.card_fin] at ht hf ⊢
    calc
      _ ≤ (b*b)*(b*(b*b)) := Nat.mul_le_mul (Nat.mul_le_mul ht hf)
        (Nat.mul_le_mul ht (Nat.mul_le_mul ht hf))
      _ = _ := by ring
  simp only [Records,Fintype.card_fun,Fintype.card_fin,gCount]
  rw [pow_mul,show 30 * room (Fintype.card ι) = room (Fintype.card ι) * 5 * 6 by ring,
    pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hs _) _

def entryRoom (l : ℕ) := width (24*l)

lemma entry_size (K : ι → Prop) : Fintype.card (Entry K) ≤ 2^entryRoom (lCount K) := by
  let r : Port K → ({i // ¬K i} × Fin 6 × Fin 2) :=
    fun a => (⟨a.1.1.1,a.2⟩,a.1.1.2,a.1.2)
  have hinj : Injective r := by
    rintro ⟨⟨⟨i,k⟩,j⟩,hi⟩ ⟨⟨⟨i',k'⟩,j'⟩,hi'⟩ he
    simp only [r,Prod.mk.injEq,Subtype.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he; rfl
  have h := Fintype.card_le_of_injective r hinj
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  rw [Fintype.card_prod,Fintype.card_bool]
  apply le_trans _ (fits_width (24*lCount K)).le
  unfold lCount; omega

def payload (p : Packet K) : Bits :=
  block (mark_size K) p.1 ++ (block (records_size p.1) p.2.1 ++ stream (entry_size K) p.2.2)

def bits (p : Packet K) : Bits := countBits (lCount K) ++ payload p

lemma read_payload {p p' : Packet K} {a b : Bits} (h : payload p ++ a = payload p' ++ b) :
    p = p' ∧ a = b := by
  obtain ⟨m,r,w⟩ := p
  obtain ⟨m',r',w'⟩ := p'
  simp only [payload, List.append_assoc] at h
  obtain ⟨rfl,h1⟩ := read_block h
  obtain ⟨rfl,h2⟩ := read_block h1
  obtain ⟨rfl,rfl⟩ := read_stream h2
  exact ⟨rfl,rfl⟩

lemma prefix_count {κ : Type} [Fintype κ] {K' : κ → Prop}
    {p : Packet K} {p' : Packet K'} (h : bits p <+: bits p') : lCount K = lCount K' := by
  obtain ⟨a,ha⟩ := h
  rw [bits,List.append_assoc,bits] at ha
  exact (read_count ha).1

lemma prefix_eq {p p' : Packet K} (h : bits p <+: bits p') : p = p' := by
  obtain ⟨a,ha⟩ := h
  rw [bits,List.append_assoc,bits] at ha
  exact (read_payload (p := p) (p' := p') (a := a) (b := [])
    (by rw [List.append_nil]; exact (read_count ha).2)).1

lemma bits_length (p : Packet K) : (bits p).length =
    2*width (lCount K)+1 + (2*kCount K +
    (30*room (Fintype.card ι)*gCount p.1 + (p.2.2.length*(entryRoom (lCount K)+1)+1))) := by
  simp only [bits,payload,List.length_append,block_length,stream_length,count_length]

theorem prefix_bits (K : ι → Prop) : IsPrefixFree (Set.range (bits (K := K))) := by
  rintro _ ⟨p,rfl⟩ _ ⟨p',rfl⟩ h
  rw [prefix_eq h]

abbrev Sites (k l : ℕ) := Fin k ⊕ Fin l
def pins (k l : ℕ) : Sites k l → Prop := Sum.elim (fun _ => True) (fun _ => False)

@[simp] lemma pins_l (k l : ℕ) : lCount (pins k l) = l := by
  let e : {i // ¬pins k l i} ≃ Fin l :=
    { toFun := fun i => match i with
        | ⟨.inl _,hi⟩ => False.elim (hi trivial)
        | ⟨.inr j,_⟩ => j
      invFun := fun j => ⟨.inr j,id⟩
      left_inv := by rintro ⟨i|j,h⟩; exact False.elim (h trivial); rfl
      right_inv := by intro; rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

@[simp] lemma pins_k (k l : ℕ) : kCount (pins k l) = k := by
  have h := counts (pins k l)
  rw [pins_l,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h
  omega

/-- With fixed ordered anchors the union over **all** particle counts
is a binary prefix code. -/
def words (k : ℕ) : Set Bits := {w | ∃ l, ∃ p : Packet (pins k l), bits p = w}

theorem all_prefix (k : ℕ) : IsPrefixFree (words k) := by
  rintro _ ⟨l,p,rfl⟩ _ ⟨l',p',rfl⟩ h
  have e := prefix_count h
  rw [pins_l,pins_l] at e
  subst l'
  exact congrArg bits (prefix_eq h)

theorem kraft (k : ℕ) : ∑' w : words k, (1 / 2 : ℝ)^w.val.length ≤ 1 := by
  simpa only [Fintype.card_bool,Nat.cast_ofNat] using
    (all_prefix k).tsum_one_div_card_pow_length_le_one

end LJ.Exp.Labels
