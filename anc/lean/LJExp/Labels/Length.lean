import LJExp.Labels.Prefix
import LJExp.Labels.Log

/-! # The cost of a packet in a bounded box

The bound uses a containing disc, so it applies to arbitrarily oriented
squares. No separation hypothesis on the input configuration is used.
-/

open Real Function InformationTheory
open scoped Classical
noncomputable section
namespace LJ.Exp.Labels
open LJ LJ.Local

variable {ι : Type} [Fintype ι] {K : ι → Prop} {τ t R ε C B : ℝ}
  {x : ι → Plane} {p : Packet K}

def packing (C : ℝ) := (1 + 2*C/d0)^2
def allowance (C : ℝ) := 24*packing C + 7
def codeConst (C ε : ℝ) :=
  32*budget (allowance C) + 728 + budget (allowance C)*(14400/ε^2)

lemma allowance_one (C : ℝ) : 1 ≤ allowance C := by
  unfold allowance packing; linarith [sq_nonneg (1+2*C/d0)]

lemma codeConst_pos (C ε : ℝ) : 0 < codeConst C ε := by
  have : 0 < allowance C := lt_of_lt_of_le zero_lt_one (allowance_one C)
  unfold codeConst budget; positivity

def Bounded (C B : ℝ) (x : ι → Plane) := ∃ z, ∀ i, ‖x i-z‖ ≤ C*B

omit [Fintype ι] in
lemma pack_good (ht : τ ≤ 1/50) (hB : 1 ≤ B) (hC : 0 ≤ C) (hb : Bounded C B x)
    {α : Type} [Fintype α] (f : α → ι) (hf : Injective f) (hg : ∀ i, Hexagonal τ x (f i)) :
    (Fintype.card α : ℝ) ≤ packing C * B^2 := by
  obtain ⟨z,hz⟩ := hb
  have h0 : 0 < B := by linarith
  have hs : Local.Sep d0 (x ∘ f) Finset.univ := by
    intro i _ j _ hij
    obtain ⟨ν,h⟩ := hg j
    exact d0_le_iff.mpr (h.le_dist ht (fun e => hij (hf e)))
  have h := Local.card_le_disc d0_pos (mul_nonneg hC h0.le) _ _ hs z (fun i _ => hz _)
  rw [Finset.card_univ] at h
  refine h.trans ?_
  rw [packing,← mul_pow]
  have := d0_pos
  exact pow_le_pow_left₀ (by positivity) (by simp only [div_eq_mul_inv]; linarith) _

theorem counts_packed (hx : Accept τ t R ε p x) (ht : τ ≤ 1/50) (hB : 1 ≤ B)
    (hC : 0 ≤ C) (hb : Bounded C B x) :
    (lCount K : ℝ) ≤ packing C*B^2 ∧ (gCount p.1 : ℝ) ≤ packing C*B^2 := by
  constructor
  · refine pack_good ht hB hC hb Subtype.val Subtype.val_injective ?_
    obtain ⟨g,_,hf,_⟩ := hx.2.2
    exact fun i => ⟨_,hf i.1 (Or.inl i.2)⟩
  · refine pack_good ht hB hC hb (fun i : Passing p.1 => i.1.1)
      (Subtype.val_injective.comp Subtype.val_injective) ?_
    rintro ⟨i,h⟩
    rw [hx.2.1] at h
    simpa [marks] using h

lemma k_pos [Nonempty ι] (hk : K = border τ R x) (ht : τ ≤ 1/50) (hR : 0 ≤ R) :
    0 < kCount K := by
  obtain ⟨i,hi⟩ := bad_exists ht x
  exact Fintype.card_pos_iff.mpr ⟨⟨i,by rw [hk]; exact bad_fixed hR hi⟩⟩

/-- The only admissible configuration with no fixed points is empty. -/
def word (p : Packet K) : Bits := if kCount K = 0 then [] else bits p

lemma length_aux (hB : 1 ≤ B) (hl : (lCount K : ℝ) ≤ packing C*B^2)
    (hg : (gCount p.1 : ℝ) ≤ packing C*B^2) :
    ((word p).length : ℝ) ≤ (32*budget (allowance C)+728) * log (2*B) * kCount K +
      (p.2.2.length : ℝ) * (budget (allowance C)*log (2*B)) := by
  let D := allowance C
  have hd : 1 ≤ D := allowance_one C
  have ht := half_log hB
  have h0 : 0 ≤ log (2*B) := by linarith
  have h1 : 0 ≤ budget (allowance C) := by unfold budget; linarith [allowance_one C]
  unfold word
  split
  · simp only [List.length_nil,Nat.cast_zero]; positivity
  rename_i hk
  have hk' : (1:ℝ) ≤ kCount K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have h2 : (1:ℝ) ≤ B^2 := by nlinarith
  have h3 : 0 ≤ packing C*B^2 := (Nat.cast_nonneg _).trans hl
  have h4 : D*B^2 = 24*(packing C*B^2)+7*B^2 := by unfold D allowance; ring
  have h5 := width_small hB hd (n := lCount K) (by linarith)
  have h6 := width_small hB hd (n := 24*lCount K) (by push_cast; linarith)
  have hk'' : (gCount p.1 : ℝ) ≤ kCount K := by
    unfold gCount kCount Passing; exact_mod_cast Fintype.card_subtype_le _
  have h7 := width_many hB hd (n := 6*Fintype.card ι+1) (Nat.cast_nonneg _) hk''
    (by linarith) (by rw [← counts K]; push_cast; linarith)
  have h8 := mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg p.2.2.length)
  have h9 := mul_le_mul_of_nonneg_left hk' (mul_nonneg h1 h0)
  have h10 := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (kCount K))
  rw [bits_length]
  unfold entryRoom room
  push_cast
  unfold D at *
  linarith

theorem length_bound (hx : Accept τ t R ε p x) (ht : τ ≤ 1/50) (hB : 1 ≤ B)
    (hC : 0 ≤ C) (hb : Bounded C B x) {S : ℝ} (hS : 0 ≤ S)
    (hc : (p.2.2.length : ℝ) ≤ 14400/ε^2 * S) :
    ((word p).length : ℝ) ≤ codeConst C ε * log (2*B) * (kCount K + S) := by
  obtain ⟨hl,hg⟩ := counts_packed hx ht hB hC hb
  apply (length_aux hB hl hg).trans
  have h0 : 0 ≤ log (2*B) := by linarith [half_log hB]
  have h1 : 0 ≤ budget (allowance C) := by unfold budget; linarith [allowance_one C]
  have h2 := mul_le_mul_of_nonneg_right hc (mul_nonneg h1 h0)
  unfold codeConst
  linarith [show 0 ≤ (32*budget (allowance C)+728)*log (2*B)*S by positivity,
    show 0 ≤ budget (allowance C)*(14400/ε^2)*log (2*B)*kCount K by positivity]

def language (k : ℕ) : Set Bits := {w | ∃ l, ∃ p : Packet (pins k l), word p = w}

theorem word_prefix (k : ℕ) : IsPrefixFree (language k) := by
  by_cases hk : k = 0
  · rintro _ ⟨l,p,rfl⟩ _ ⟨l',p',rfl⟩ _
    simp [word,hk]
  · simpa only [language,word,pins_k,hk,↓reduceIte,words] using all_prefix k

theorem word_kraft (k : ℕ) : ∑' w : language k, (1/2 : ℝ)^w.val.length ≤ 1 := by
  simpa only [Fintype.card_bool,Nat.cast_ofNat] using
    (word_prefix k).tsum_one_div_card_pow_length_le_one

end LJ.Exp.Labels
