import HeatNotation
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

namespace MilnorHeat

/-! The coordinates are stored in adjacent pairs. The unrotated frequency is stored doubled,
so both the integral and the all-half-integral cosets have integer coordinates. -/
namespace Coordinates

def evenSite (i : Site) : Site := ⟨i.val / 2 * 2, by have := i.isLt; omega⟩
def oddSite (i : Site) : Site := ⟨i.val / 2 * 2 + 1, by have := i.isLt; omega⟩

def pairFirst (j : Fin 8) : Site := ⟨2 * j.val, by have := j.isLt; omega⟩
def pairSecond (j : Fin 8) : Site := ⟨2 * j.val + 1, by have := j.isLt; omega⟩

/-- Pairwise inverse rotation, from integer Construction A coordinates to doubled original
coordinates. On one pair this sends (p,q) to (p+q,p-q). -/
def doubled (v : Vec) : Vec := fun i =>
  if i.val % 2 = 0 then v (evenSite i) + v (oddSite i)
  else v (evenSite i) - v (oddSite i)

/-- The forward rotation on an original frequency in doubled coordinates. Division is exact
on every pair in the lattice. -/
def rotate (x : Vec) : Vec := fun i =>
  if i.val % 2 = 0 then (x (evenSite i) + x (oddSite i)) / 2
  else (x (evenSite i) - x (oddSite i)) / 2

private theorem sites : ∀ i : Site, evenSite (evenSite i) = evenSite i ∧
    oddSite (evenSite i) = oddSite i ∧ evenSite (oddSite i) = evenSite i ∧
    oddSite (oddSite i) = oddSite i ∧ (evenSite i).val % 2 = 0 ∧
    (oddSite i).val % 2 = 1 ∧ (i.val % 2 = 0 → evenSite i = i) ∧
    (i.val % 2 ≠ 0 → oddSite i = i) := by decide

@[simp] theorem rotate_doubled (v : Vec) : rotate (doubled v) = v := by
  funext i
  obtain ⟨a,b,c,d,e,f,g,h⟩ := sites i
  by_cases hi : i.val % 2 = 0
  · simp only [rotate, doubled, hi, a, b, c, d, e, f, if_true, if_false,
      show (1 : ℕ) ≠ 0 by decide]
    have hi' := congrArg v (g hi)
    omega
  · simp only [rotate, doubled, hi, a, b, c, d, e, f, if_true, if_false,
      show (1 : ℕ) ≠ 0 by decide]
    have hi' := congrArg v (h hi)
    omega

/-- All doubled coordinates within a pair have the same parity. -/
def pairParity (x : Vec) : Prop := ∀ i : Site, x (evenSite i) % 2 = x (oddSite i) % 2

theorem doubled_rotate (x : Vec) (hx : pairParity x) : doubled (rotate x) = x := by
  funext i
  obtain ⟨a,b,c,d,e,f,g,h⟩ := sites i
  have hh := hx i
  by_cases hi : i.val % 2 = 0
  · simp only [doubled, rotate, hi, a, b, c, d, e, f, if_true, if_false,
      show (1 : ℕ) ≠ 0 by decide]
    have hi' := congrArg x (g hi)
    omega
  · simp only [doubled, rotate, hi, a, b, c, d, e, f, if_true, if_false,
      show (1 : ℕ) ≠ 0 by decide]
    have hi' := congrArg x (h hi)
    omega

private theorem paired_sites : ∀ j : Fin 8,
    evenSite (pairFirst j) = pairFirst j ∧ oddSite (pairFirst j) = pairSecond j ∧
    evenSite (pairSecond j) = pairFirst j ∧ oddSite (pairSecond j) = pairSecond j ∧
    (pairFirst j).val % 2 = 0 ∧ (pairSecond j).val % 2 = 1 := by decide

@[simp] theorem doubled_first (v : Vec) (j : Fin 8) :
    doubled v (pairFirst j) = v (pairFirst j) + v (pairSecond j) := by
  obtain ⟨a,b,_,_,h,_⟩ := paired_sites j
  simp [doubled, a, b, h]

@[simp] theorem doubled_second (v : Vec) (j : Fin 8) :
    doubled v (pairSecond j) = v (pairFirst j) - v (pairSecond j) := by
  obtain ⟨_,_,a,b,_,h⟩ := paired_sites j
  simp [doubled, a, b, h]

theorem sum_pairs (f : Site → ℤ) :
    ∑ i, f i = ∑ j : Fin 8, (f (pairFirst j) + f (pairSecond j)) := by
  simp [Fin.sum_univ_succ, pairFirst, pairSecond]; ring

theorem energy_doubled (v : Vec) : energy (doubled v) = 2 * energy v := by
  unfold energy
  rw [sum_pairs, sum_pairs (fun i => v i ^ 2), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [doubled_first, doubled_second]
  ring

/-- The physical frequency pairing with e₁−e₂ is half the difference of the doubled
coordinates, exactly the second rotated coordinate. -/
theorem root_pairing (v : Vec) :
    doubled v 0 - doubled v 1 = 2 * v 1 := by
  change (v 0 + v 1) - (v 0 - v 1) = 2 * v 1
  ring

/-- A doubled original coordinate has a single parity throughout each D⁺ block. -/
def blockParity (x : Vec) (b : Fin 4 → Fin 8) (r : Fin 8) : Prop :=
  ∀ k, bits x (fstSite (b k)) = bits x (fstSite r) ∧
       bits x (sndSite (b k)) = bits x (fstSite r)

/-- Twice the sum of the actual (possibly half-integral) coordinates in an eight-block. -/
def blockTotal (x : Vec) (b : Fin 4 → Fin 8) : ℤ :=
  ∑ k, (x (fstSite (b k)) + x (sndSite (b k)))

/-- The two D₈⁺ factors. Since 8/2 is even, the coordinate sum of both the integral and
half-integral coset is even; in doubled coordinates this is divisibility by four. -/
def OriginalLeft (x : Vec) : Prop :=
  blockParity x lowPair 0 ∧ blockParity x highPair 4 ∧
  blockTotal x lowPair % 4 = 0 ∧ blockTotal x highPair % 4 = 0

/-- The single D₁₆⁺ factor, in doubled coordinates. -/
def OriginalRight (x : Vec) : Prop :=
  (∀ j : Fin 8, bits x (fstSite j) = bits x (fstSite 0) ∧
      bits x (sndSite j) = bits x (fstSite 0)) ∧
    (blockTotal x lowPair + blockTotal x highPair) % 4 = 0

private theorem parity_add (a b : ℤ) : decide ((a + b) % 2 = 1) =
    xor (decide (a % 2 = 1)) (decide (b % 2 = 1)) := by
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;>
    simp [ha, hb] <;> omega

private theorem parity_sub (a b : ℤ) : decide ((a - b) % 2 = 1) =
    decide ((a + b) % 2 = 1) := by
  have : (a - b) % 2 = (a + b) % 2 := by omega
  rw [this]

@[simp] theorem bit_doubled_fst (v : Vec) (j : Fin 8) :
    bits (doubled v) (fstSite j) = flipBit (bits v) j := by
  change decide (doubled v (pairFirst j) % 2 = 1) = _
  rw [doubled_first]
  exact parity_add _ _

@[simp] theorem bit_doubled_snd (v : Vec) (j : Fin 8) :
    bits (doubled v) (sndSite j) = flipBit (bits v) j := by
  change decide (doubled v (pairSecond j) % 2 = 1) = _
  rw [doubled_second, parity_sub]
  exact parity_add _ _

private theorem bit_val (a : ℤ) : ((decide (a % 2 = 1)).toNat : ℤ) = a % 2 := by
  by_cases ha : a % 2 = 1 <;> simp [ha]; omega

private theorem block_total_doubled (v : Vec) (b : Fin 4 → Fin 8) :
    blockTotal (doubled v) b = 2 * ∑ k, v (fstSite (b k)) := by
  unfold blockTotal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change doubled v (pairFirst (b k)) + doubled v (pairSecond (b k)) = _
  rw [doubled_first, doubled_second]
  change _ = 2 * v (pairFirst (b k))
  ring

private theorem block_bit_sum (v : Vec) (b : Fin 4 → Fin 8) :
    (blockSum (bits v) b : ℤ) % 2 = (∑ k, v (fstSite (b k))) % 2 := by
  unfold blockSum bits
  simp only [Nat.cast_sum, bit_val]
  simp only [Fin.sum_univ_four]
  omega

@[simp] theorem originalLeft_doubled_iff (v : Vec) :
    OriginalLeft (doubled v) ↔ LeftCode (bits v) := by
  simp only [OriginalLeft, LeftCode, blockParity, bit_doubled_fst, bit_doubled_snd,
    and_self, block_total_doubled]
  have h₁ := block_bit_sum v lowPair
  have h₂ := block_bit_sum v highPair
  constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨a,b,by omega,by omega⟩

@[simp] theorem originalRight_doubled_iff (v : Vec) :
    OriginalRight (doubled v) ↔ RightCode (bits v) := by
  simp only [OriginalRight, RightCode, bit_doubled_fst, bit_doubled_snd, and_self,
    block_total_doubled]
  have h₁ := block_bit_sum v lowPair
  have h₂ := block_bit_sum v highPair
  constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a,by omega⟩

private theorem residue_eq_of_bit_eq (x : Vec) (i j : Site) (h : bits x i = bits x j) :
    x i % 2 = x j % 2 := by
  by_cases hi : x i % 2 = 1 <;> by_cases hj : x j % 2 = 1 <;>
    simp [bits, hi, hj] at h <;> omega

private theorem all_pairs : ∀ i : Site, ∃ j : Fin 8, evenSite i = fstSite j ∧
    oddSite i = sndSite j := by decide
private theorem all_blocks : ∀ j : Fin 8, ∃ k : Fin 4, j = lowPair k ∨ j = highPair k :=
  by decide

theorem pairParity_left (x : Vec) (h : OriginalLeft x) : pairParity x := by
  intro i
  obtain ⟨j,a,b⟩ := all_pairs i
  rw [a,b]
  apply residue_eq_of_bit_eq
  obtain ⟨k,hk|hk⟩ := all_blocks j
  · subst j
    exact (h.1 k).1.trans (h.1 k).2.symm
  · subst j
    exact (h.2.1 k).1.trans (h.2.1 k).2.symm

theorem pairParity_right (x : Vec) (h : OriginalRight x) : pairParity x := by
  intro i
  obtain ⟨j,a,b⟩ := all_pairs i
  rw [a,b]
  apply residue_eq_of_bit_eq
  exact (h.1 j).1.trans (h.1 j).2.symm

/-- Equivalence from doubled original frequencies to Construction A integer coordinates. -/
def leftEquiv : {x : Vec // OriginalLeft x} ≃ {v : Vec // LeftCode (bits v)} where
  toFun x := ⟨rotate x.val, (originalLeft_doubled_iff _).mp (by
    rw [doubled_rotate _ (pairParity_left _ x.property)]; exact x.property)⟩
  invFun v := ⟨doubled v.val, (originalLeft_doubled_iff _).mpr v.property⟩
  left_inv x := Subtype.ext (doubled_rotate _ (pairParity_left _ x.property))
  right_inv v := Subtype.ext (rotate_doubled _)

def rightEquiv : {x : Vec // OriginalRight x} ≃ {v : Vec // RightCode (bits v)} where
  toFun x := ⟨rotate x.val, (originalRight_doubled_iff _).mp (by
    rw [doubled_rotate _ (pairParity_right _ x.property)]; exact x.property)⟩
  invFun v := ⟨doubled v.val, (originalRight_doubled_iff _).mpr v.property⟩
  left_inv x := Subtype.ext (doubled_rotate _ (pairParity_right _ x.property))
  right_inv v := Subtype.ext (rotate_doubled _)

end Coordinates
end MilnorHeat
