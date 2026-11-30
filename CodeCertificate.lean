import HeatNotation
import Mathlib.Tactic

/-! Exact parametrizations of the two shortened length-sixteen codes.  The seven
free bits index each code without repetition.  Weight comparison is a finite
kernel computation on those seven bits. -/

namespace MilnorHeat

abbrev Seed := Fin 7 → Bool
abbrev Short (P : Word → Prop) := {w : Word // P w ∧ w 1 = false}

def leftWord (s : Seed) : Word :=
  let a := s 0; let b := s 1; let c := s 2; let d := xor a (xor b c)
  let e := s 3; let f := s 4; let g := s 5; let h := xor e (xor f g)
  let k := s 6
  ![a, false, b, xor b a, c, xor c a, d, xor d a,
    e, xor e k, f, xor f k, g, xor g k, h, xor h k]

def rightWord (s : Seed) : Word :=
  let a := s 0; let b := s 1; let c := s 2; let d := s 3
  let e := s 4; let f := s 5; let g := s 6
  let h := xor a (xor b (xor c (xor d (xor e (xor f g)))))
  ![a, false, b, xor b a, c, xor c a, d, xor d a,
    e, xor e a, f, xor f a, g, xor g a, h, xor h a]

private def readLeft (w : Word) : Seed :=
  ![w 0, w 2, w 4, w 8, w 10, w 12, flipBit w 4]
private def readRight (w : Word) : Seed :=
  ![w 0, w 2, w 4, w 6, w 8, w 10, w 12]

private def parity4 (a b c d : Bool) := xor a (xor b (xor c d))
private def count4 (a b c d : Bool) := a.toNat + (b.toNat + (c.toNat + d.toNat))

private theorem count4_parity : ∀ a b c d : Bool,
    count4 a b c d % 2 = (parity4 a b c d).toNat := by decide

private theorem two_parities : ∀ a b c d e f g h : Bool,
    (count4 a b c d + count4 e f g h) % 2 = 0 ↔
      parity4 a b c d = parity4 e f g h := by decide

private theorem block_low (w : Word) : blockSum w lowPair =
    count4 (w 0) (w 2) (w 4) (w 6) := by
  simp [blockSum, Fin.sum_univ_succ, fstSite, lowPair, count4]
private theorem block_high (w : Word) : blockSum w highPair =
    count4 (w 8) (w 10) (w 12) (w 14) := by
  simp [blockSum, Fin.sum_univ_succ, fstSite, highPair, count4]


private theorem short_pair {w : Word} {j : Fin 8} (hz : w 1 = false)
    (h : flipBit w j = flipBit w 0) :
    xor (w (fstSite j)) (w 0) = w (sndSite j) := by
  have pair : ∀ a b c : Bool, xor a b = xor c false → xor a c = b := by decide
  change xor (w (fstSite j)) (w (sndSite j)) = xor (w 0) (w 1) at h
  rw [hz] at h
  exact pair _ _ _ h

private theorem left_complete (w : Short LeftCode) : leftWord (readLeft w.val) = w.val := by
  obtain ⟨⟨hl,hr,hp,hq⟩, hz⟩ := w.property
  rw [block_low, count4_parity] at hp
  rw [block_high, count4_parity] at hq
  have hpar : ∀ a b c d, (parity4 a b c d).toNat = 0 →
      xor a (xor b c) = d := by decide
  have h6 := hpar _ _ _ _ hp
  have h14 := hpar _ _ _ _ hq
  have repair : ∀ a b x y : Bool, xor a b = xor x y → xor a (xor x y) = b := by decide
  have h3 : xor (w.val 2) (w.val 0) = w.val 3 :=
    short_pair hz (hl 1)
  have h5 : xor (w.val 4) (w.val 0) = w.val 5 :=
    short_pair hz (hl 2)
  have h7 : xor (w.val 6) (w.val 0) = w.val 7 :=
    short_pair hz (hl 3)
  have h9 : xor (w.val 8) (flipBit w.val 4) = w.val 9 := repair _ _ _ _ (hr 0)
  have h11 : xor (w.val 10) (flipBit w.val 4) = w.val 11 := repair _ _ _ _ (hr 1)
  have h13 : xor (w.val 12) (flipBit w.val 4) = w.val 13 := repair _ _ _ _ (hr 2)
  have h15 : xor (w.val 14) (flipBit w.val 4) = w.val 15 := repair _ _ _ _ (hr 3)
  have h7' := h7
  rw [← h6] at h7'
  have h15' := h15
  rw [← h14] at h15'
  funext i
  fin_cases i <;> first | rfl | exact hz.symm | assumption

private theorem right_complete (w : Short RightCode) : rightWord (readRight w.val) = w.val := by
  obtain ⟨⟨hflip,hpar⟩,hz⟩ := w.property
  rw [block_low, block_high, two_parities] at hpar
  have parity : ∀ a b c d e f g h : Bool, parity4 a b c d = parity4 e f g h →
      xor a (xor b (xor c (xor d (xor e (xor f g))))) = h := by decide
  have h14 := parity _ _ _ _ _ _ _ _ hpar
  have h3 : xor (w.val 2) (w.val 0) = w.val 3 :=
    short_pair hz (hflip 1)
  have h5 : xor (w.val 4) (w.val 0) = w.val 5 :=
    short_pair hz (hflip 2)
  have h7 : xor (w.val 6) (w.val 0) = w.val 7 :=
    short_pair hz (hflip 3)
  have h9 : xor (w.val 8) (w.val 0) = w.val 9 :=
    short_pair hz (hflip 4)
  have h11 : xor (w.val 10) (w.val 0) = w.val 11 :=
    short_pair hz (hflip 5)
  have h13 : xor (w.val 12) (w.val 0) = w.val 13 :=
    short_pair hz (hflip 6)
  have h15 : xor (w.val 14) (w.val 0) = w.val 15 :=
    short_pair hz (hflip 7)
  have h15' := h15
  rw [← h14] at h15'
  funext i
  fin_cases i <;> first | rfl | exact hz.symm | assumption

private instance (w : Word) : Decidable (LeftCode w) := by
  unfold LeftCode
  infer_instance

private instance (w : Word) : Decidable (RightCode w) := by
  unfold RightCode
  infer_instance

private theorem seed_values (s : Seed) : ![s 0, s 1, s 2, s 3, s 4, s 5, s 6] = s := by
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem left_encoded : ∀ a b c d e f g : Bool,
    let w := leftWord ![a,b,c,d,e,f,g]
    LeftCode w ∧ w 1 = false := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem right_encoded : ∀ a b c d e f g : Bool,
    let w := rightWord ![a,b,c,d,e,f,g]
    RightCode w ∧ w 1 = false := by decide

def leftSeedEquiv : Seed ≃ Short LeftCode where
  toFun s := ⟨leftWord s, by
    simpa only [seed_values] using left_encoded (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6)⟩
  invFun w := readLeft w.val
  left_inv s := by
    have cancel : ∀ a b : Bool, xor a (xor a b) = b := by decide
    funext i
    fin_cases i <;> first | rfl | exact cancel _ _
  right_inv w := Subtype.ext (left_complete w)

def rightSeedEquiv : Seed ≃ Short RightCode where
  toFun s := ⟨rightWord s, by
    simpa only [seed_values] using right_encoded (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6)⟩
  invFun w := readRight w.val
  left_inv s := by funext i; fin_cases i <;> rfl
  right_inv w := Subtype.ext (right_complete w)

end MilnorHeat
