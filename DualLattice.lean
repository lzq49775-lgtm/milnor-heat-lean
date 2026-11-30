import LatticeCoordinates
import Mathlib.Tactic

/-! Self-duality with the Fourier convention exp(2πi⟨x,ξ⟩). Original spatial vectors
are real throughout. Thus the dual is tested against *all* real candidate frequencies. -/
namespace MilnorHeat.Duality
open scoped BigOperators

def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i, x i * y i

def dual {n : ℕ} (L : (Fin n → ℝ) → Prop) (y : Fin n → ℝ) : Prop :=
  ∀ x, L x → ∃ a : ℤ, dot y x = (a : ℝ)

/-- The integer checkerboard lattice plus its translate by the all-halves vector.
An unrestricted integer coefficient of the glue vector represents the same two cosets
when the dimension is even. -/
def dplus {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∃ (s : ℤ) (z : Fin n → ℤ) (k : ℤ),
    (∀ i, x i = (z i : ℝ) + (s : ℝ) / 2) ∧ (∑ i, z i) = 2 * k

private theorem integral_dot {n m : ℕ} (hn : n = 4 * m) {x y : Fin n → ℝ}
    (hx : dplus x) (hy : dplus y) : ∃ a : ℤ, dot y x = (a : ℝ) := by
  obtain ⟨s,z,k,hz,hk⟩ := hx
  obtain ⟨r,w,l,hw,hl⟩ := hy
  refine ⟨(∑ i, w i * z i) + s*l + r*k + m*r*s, ?_⟩
  have hzsum : ∑ i, (z i : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk
  have hwsum : ∑ i, (w i : ℝ) = 2 * (l : ℝ) := by exact_mod_cast hl
  have hcard : (n : ℝ) = 4 * (m : ℝ) := by exact_mod_cast hn
  unfold dot
  simp_rw [hw, hz, add_mul, mul_add]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hzsum, hwsum, hcard]
  push_cast
  ring

private def coordinate {n : ℕ} (j : Fin n) (i : Fin n) : ℤ := if i = j then 1 else 0
private theorem coordinate_sum {n : ℕ} (j : Fin n) : ∑ i, coordinate j i = 1 := by
  simp [coordinate]
private theorem dot_coordinate {n : ℕ} (y : Fin n → ℝ) (j : Fin n) :
    (∑ i, y i * (coordinate j i : ℝ)) = y j := by
  simp [coordinate, apply_ite, mul_ite]

private theorem integral_checkerboard {n : ℕ} (z : Fin n → ℤ) (k : ℤ)
    (hk : ∑ i, z i = 2 * k) : dplus (fun i => (z i : ℝ)) := by
  exact ⟨0,z,k,by simp,hk⟩

private theorem of_dual {n m : ℕ} (o : Fin n) (hn : n = 4 * m) (y : Fin n → ℝ)
    (hy : dual dplus y) : dplus y := by
  have htwice : ∃ a : ℤ, y o * 2 = (a : ℝ) := by
    let z := fun i => coordinate o i * 2
    have hz : ∑ i, z i = 2 * 1 := by simp [z, ← Finset.sum_mul, coordinate_sum]
    obtain ⟨a,ha⟩ := hy _ (integral_checkerboard z 1 hz)
    refine ⟨a, ?_⟩
    simpa [dot, z, ← mul_assoc, ← Finset.sum_mul, dot_coordinate] using ha
  have hdiff (j : Fin n) : ∃ a : ℤ, y j - y o = (a : ℝ) := by
    let z := fun i => coordinate j i - coordinate o i
    have hz : ∑ i, z i = 2 * 0 := by simp [z, Finset.sum_sub_distrib, coordinate_sum]
    obtain ⟨a,ha⟩ := hy _ (integral_checkerboard z 0 hz)
    refine ⟨a,?_⟩
    simpa [dot, z, mul_sub, Finset.sum_sub_distrib, dot_coordinate] using ha
  have hglue : dplus (fun _ : Fin n => (1:ℝ)/2) := by
    refine ⟨1,fun _ => 0,0,?_,?_⟩ <;> simp
  obtain ⟨g,hg⟩ := hy _ hglue
  have hsumy : (∑ i, y i) * (1/2 : ℝ) = (g : ℝ) := by
    simpa only [dot, ← Finset.sum_mul] using hg
  obtain ⟨s,hs⟩ := htwice
  choose z hz using hdiff
  refine ⟨s,z,g - m*s,fun i => by linarith [hz i],?_⟩
  have hsumz : (∑ i, (z i : ℝ)) = ∑ i, (y i - y o) := by
    apply Finset.sum_congr rfl; intro i _; exact (hz i).symm
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsumz
  have hcard : (n : ℝ) = 4 * (m : ℝ) := by exact_mod_cast hn
  have eqsum : ∑ i, (z i : ℝ) = 2 * ((g:ℝ) - (m:ℝ)*s) := by
    rw [hcard] at hsumz
    linear_combination hsumz + 2 * hsumy - 2 * (m:ℝ) * hs
  exact_mod_cast eqsum

/-- Self-duality for dimensions divisible by four, including each constituent used here. -/
theorem dplus_selfDual {n m : ℕ} (o : Fin n) (hn : n = 4 * m) (y : Fin n → ℝ) :
    dual dplus y ↔ dplus y :=
  ⟨of_dual o hn y, fun hy _ hx => integral_dot hn hx hy⟩

def leftSpatial (x : Site → ℝ) : Prop :=
  dplus (fun i : Fin 8 => x (i.castAdd 8)) ∧ dplus (fun i : Fin 8 => x (Fin.natAdd 8 i))

def rightSpatial (x : Site → ℝ) : Prop := dplus x

private theorem zero_dplus {n : ℕ} : dplus (fun _ : Fin n => (0:ℝ)) :=
  ⟨0,fun _ => 0,0,by simp,by simp⟩

private theorem dot_halves (x y : Site → ℝ) :
    dot y x = dot (fun i : Fin 8 => y (i.castAdd 8)) (fun i => x (i.castAdd 8)) +
      dot (fun i : Fin 8 => y (Fin.natAdd 8 i)) (fun i => x (Fin.natAdd 8 i)) :=
  Fin.sum_univ_add (a := 8) (b := 8) (fun i => y i * x i)

theorem left_selfDual (y : Site → ℝ) : dual leftSpatial y ↔ leftSpatial y := by
  constructor
  · intro hy
    constructor
    · apply (dplus_selfDual (0 : Fin 8) (m := 2) rfl _).mp
      intro u hu
      let v : Site → ℝ := Fin.append u (fun _ : Fin 8 => 0)
      have hv : leftSpatial v := by simpa only [leftSpatial,v,Fin.append_left,Fin.append_right] using And.intro hu (zero_dplus (n:=8))
      obtain ⟨a,ha⟩ := hy v hv
      refine ⟨a,?_⟩
      rw [dot_halves] at ha
      simpa only [v, dot, Fin.append_left, Fin.append_right, mul_zero, Finset.sum_const_zero, add_zero, zero_add] using ha
    · apply (dplus_selfDual (0 : Fin 8) (m := 2) rfl _).mp
      intro u hu
      let v : Site → ℝ := Fin.append (fun _ : Fin 8 => 0) u
      have hv : leftSpatial v := by simpa only [leftSpatial,v,Fin.append_left,Fin.append_right] using And.intro (zero_dplus (n:=8)) hu
      obtain ⟨a,ha⟩ := hy v hv
      refine ⟨a,?_⟩
      rw [dot_halves] at ha
      simpa only [v, dot, Fin.append_left, Fin.append_right, mul_zero, Finset.sum_const_zero, add_zero, zero_add] using ha
  · intro hy x hx
    obtain ⟨a,ha⟩ := integral_dot (m:=2) rfl hx.1 hy.1
    obtain ⟨b,hb⟩ := integral_dot (m:=2) rfl hx.2 hy.2
    exact ⟨a+b,by rw [dot_halves,ha,hb,Int.cast_add]⟩

theorem right_selfDual (y : Site → ℝ) : dual rightSpatial y ↔ rightSpatial y :=
  dplus_selfDual (0 : Site) (m := 4) rfl y

private def rawBlock {n : ℕ} (o : Fin n) (d : Fin n → ℤ) : Prop :=
  (∀ i, d i % 2 = d o % 2) ∧ (∑ i, d i) % 4 = 0

private theorem total_doubled {n m : ℕ} (hn : n = 4*m) (d z : Fin n → ℤ) (s : ℤ)
    (h : ∀ i, d i = 2*z i + s) :
    (∑ i, d i) = 2 * (∑ i, z i) + 4*((m:ℤ)*s) := by
  simp_rw [h]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [show (n:ℤ) = 4*m by exact_mod_cast hn]
  ring

private theorem half_iff_raw {n m : ℕ} (o : Fin n) (hn : n = 4*m) (d : Fin n → ℤ) :
    dplus (fun i => (d i : ℝ)/2) ↔ rawBlock o d := by
  constructor
  · rintro ⟨s,z,k,hz,hk⟩
    have h (i) : d i = 2*z i + s := by
      have : (d i : ℝ) = 2*(z i : ℝ) + (s:ℝ) := by linarith [hz i]
      exact_mod_cast this
    constructor
    · intro i; rw [h i,h o]; omega
    · rw [total_doubled hn d z s h, hk]; omega
  · rintro ⟨hp,ht⟩
    let z := fun i => (d i - d o) / 2
    have h (i) : d i = 2*z i + d o := by
      have := hp i
      dsimp [z]; omega
    have htot := total_doubled hn d z (d o) h
    refine ⟨d o,z,(∑ i, z i)/2,?_,by omega⟩
    intro i
    have heq : (d i : ℝ) = 2 * (z i : ℝ) + (d o : ℝ) := by exact_mod_cast h i
    linarith

/-- Every spatial vector has exact doubled integer coordinates. -/
private theorem exists_doubled {n : ℕ} {x : Fin n → ℝ} (hx : dplus x) :
    ∃ d : Fin n → ℤ, ∀ i, x i = (d i : ℝ)/2 := by
  obtain ⟨s,z,_,hz,_⟩ := hx
  refine ⟨fun i => 2*z i + s,fun i => ?_⟩
  push_cast; linarith [hz i]

open Coordinates

private theorem parity_iff_bit (d : Vec) (i j : Site) :
    d i % 2 = d j % 2 ↔ bits d i = bits d j := by
  unfold bits
  by_cases a : d i % 2 = 1 <;> by_cases b : d j % 2 = 1 <;> simp [a,b] <;> omega

private theorem block_parity_iff (d : Vec) (t : Fin 8 → Site) (b : Fin 4 → Fin 8) (r : Fin 8)
    (hr : t 0 = fstSite r)
    (hcover : ∀ i, ∃ k, t i = fstSite (b k) ∨ t i = sndSite (b k))
    (hin : ∀ k, ∃ i j, t i = fstSite (b k) ∧ t j = sndSite (b k)) :
    (∀ i, d (t i) % 2 = d (t 0) % 2) ↔ blockParity d b r := by
  simp only [parity_iff_bit, hr, blockParity]
  constructor
  · intro h k
    obtain ⟨i,j,hi,hj⟩ := hin k
    rw [← hi,← hj]; exact ⟨h _,h _⟩
  · intro h i
    obtain ⟨k,hk|hk⟩ := hcover i
    · rw [hk]; exact (h k).1
    · rw [hk]; exact (h k).2

private theorem sum_low (d : Vec) :
    (∑ i : Fin 8, d (i.castAdd 8)) = blockTotal d lowPair := by
  simp only [blockTotal, Fin.sum_univ_four, Fin.sum_univ_eight]
  change d 0+d 1+d 2+d 3+d 4+d 5+d 6+d 7 =
    (d 0+d 1)+(d 2+d 3)+(d 4+d 5)+(d 6+d 7)
  ac_rfl

private theorem sum_high (d : Vec) :
    (∑ i : Fin 8, d (Fin.natAdd 8 i)) = blockTotal d highPair := by
  simp only [blockTotal, Fin.sum_univ_four, Fin.sum_univ_eight]
  change d 8+d 9+d 10+d 11+d 12+d 13+d 14+d 15 =
    (d 8+d 9)+(d 10+d 11)+(d 12+d 13)+(d 14+d 15)
  ac_rfl

/-- The spatial lattice formula agrees with the exact integer input of the heat proof. -/
theorem left_half_iff (d : Vec) : leftSpatial (fun i => (d i : ℝ)/2) ↔ OriginalLeft d := by
  change (dplus (fun i : Fin 8 => (d (i.castAdd 8) : ℝ)/2) ∧
    dplus (fun i : Fin 8 => (d (Fin.natAdd 8 i) : ℝ)/2)) ↔ OriginalLeft d
  rw [half_iff_raw (0 : Fin 8) (m:=2) rfl (fun i => d (i.castAdd 8)),
      half_iff_raw (0 : Fin 8) (m:=2) rfl (fun i => d (Fin.natAdd 8 i))]
  unfold rawBlock OriginalLeft
  rw [block_parity_iff d (fun i => i.castAdd 8) lowPair 0 rfl (by decide) (by decide),
      block_parity_iff d (Fin.natAdd 8) highPair 4 rfl (by decide) (by decide),
      sum_low,sum_high]
  tauto

theorem right_half_iff (d : Vec) : rightSpatial (fun i => (d i : ℝ)/2) ↔ OriginalRight d := by
  rw [rightSpatial, half_iff_raw (0:Site) (m:=4) rfl d]
  unfold rawBlock OriginalRight
  simp only [parity_iff_bit]
  have hsum : (∑ i, d i) = blockTotal d lowPair + blockTotal d highPair := by
    rw [← sum_low, ← sum_high]; exact Fin.sum_univ_add (a:=8) (b:=8) d
  rw [hsum]
  constructor
  · rintro ⟨h,s⟩; exact ⟨fun _ => ⟨h _, h _⟩,s⟩
  · rintro ⟨h,s⟩
    refine ⟨fun i => ?_,s⟩
    have cov : ∀ i : Site, ∃ j : Fin 8, i = fstSite j ∨ i = sndSite j := by decide
    obtain ⟨j,hj|hj⟩ := cov i
    · subst i; exact (h j).1
    · subst i; exact (h j).2

private theorem exists_left_half {x : Site → ℝ} (hx : leftSpatial x) :
    ∃ d : Vec, ∀ i, x i = (d i : ℝ)/2 := by
  obtain ⟨a,ha⟩ := exists_doubled hx.1
  obtain ⟨b,hb⟩ := exists_doubled hx.2
  refine ⟨Fin.append a b, ?_⟩
  apply Fin.addCases (m := 8) (n := 8) (motive := fun i => x i = ((Fin.append a b i : ℤ) : ℝ)/2)
  · intro j; rw [Fin.append_left]; exact ha j
  · intro j; rw [Fin.append_right]; exact hb j

private noncomputable def freqEquiv (L : (Site → ℝ) → Prop) (R : Vec → Prop)
    (hs : ∀ y, dual L y ↔ L y)
    (hr : ∀ d : Vec, L (fun i => (d i : ℝ)/2) ↔ R d)
    (he : ∀ x, L x → ∃ d : Vec, ∀ i, x i = (d i : ℝ)/2) :
    {d : Vec // R d} ≃ {x : Site → ℝ // dual L x} := by
  let f : {d : Vec // R d} → {x : Site → ℝ // dual L x} :=
    fun d => ⟨fun i => (d.val i : ℝ)/2,(hs _).mpr ((hr d.val).mpr d.property)⟩
  apply Equiv.ofBijective f
  constructor
  · intro d₁ d₂ h
    apply Subtype.ext; funext i
    have eq := congrArg (fun q : {x : Site → ℝ // dual L x} => q.val i) h
    change (d₁.val i : ℝ)/2 = (d₂.val i : ℝ)/2 at eq
    have : (d₁.val i : ℝ) = (d₂.val i : ℝ) := by linarith
    exact_mod_cast this
  · intro y
    have h := (hs y.val).mp y.property
    obtain ⟨d,hd⟩ := he y.val h
    have eq : y.val = fun i => (d i : ℝ)/2 := funext hd
    exact ⟨⟨d,(hr d).mp (eq ▸ h)⟩,Subtype.ext eq.symm⟩

noncomputable def leftFreqEquiv :
    {d : Vec // OriginalLeft d} ≃ {x : Site → ℝ // dual leftSpatial x} :=
  freqEquiv _ _ left_selfDual left_half_iff (fun _ h => exists_left_half h)

noncomputable def rightFreqEquiv :
    {d : Vec // OriginalRight d} ≃ {x : Site → ℝ // dual rightSpatial x} :=
  freqEquiv _ _ right_selfDual right_half_iff (fun _ h => exists_doubled h)

@[simp] theorem leftFreqEquiv_apply (d : {d : Vec // OriginalLeft d}) (i : Site) :
    (leftFreqEquiv d).val i = (d.val i : ℝ)/2 := rfl

@[simp] theorem rightFreqEquiv_apply (d : {d : Vec // OriginalRight d}) (i : Site) :
    (rightFreqEquiv d).val i = (d.val i : ℝ)/2 := rfl

end MilnorHeat.Duality
