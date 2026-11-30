import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi

namespace MilnorHeat

abbrev Site := Fin 16
abbrev Vec := Site → ℤ
abbrev Word := Site → Bool

def bits (v : Vec) : Word := fun i => decide (v i % 2 = 1)
def wt (w : Word) : ℕ := (Finset.univ.filter (fun i => w i = true)).card
def energy (v : Vec) : ℤ := ∑ i, (v i)^2

def fstSite (j : Fin 8) : Site := ⟨2 * j.val, by omega⟩
def sndSite (j : Fin 8) : Site := ⟨2 * j.val + 1, by omega⟩
def lowPair (k : Fin 4) : Fin 8 := ⟨k.val, by omega⟩
def highPair (k : Fin 4) : Fin 8 := ⟨k.val + 4, by omega⟩

def flipBit (w : Word) (j : Fin 8) : Bool := xor (w (fstSite j)) (w (sndSite j))
def blockSum (w : Word) (b : Fin 4 → Fin 8) : ℕ :=
  ∑ k, (w (fstSite (b k))).toNat

def LeftCode (w : Word) : Prop :=
  (∀ k : Fin 4, flipBit w (lowPair k) = flipBit w 0) ∧
  (∀ k : Fin 4, flipBit w (highPair k) = flipBit w 4) ∧
  blockSum w lowPair % 2 = 0 ∧ blockSum w highPair % 2 = 0

def RightCode (w : Word) : Prop :=
  (∀ j : Fin 8, flipBit w j = flipBit w 0) ∧
  (blockSum w lowPair + blockSum w highPair) % 2 = 0

end MilnorHeat
