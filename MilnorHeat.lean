import WeightCertificate
import ShellMatching
import HeatTrace
import LatticeCoordinates
import DualLattice

/-! Root-direction heat-kernel integrals for the two volume-one Milnor tori.
The coordinates indexing the Fourier expansion below are twice the actual
dual-lattice frequencies. Both Milnor lattices are self-dual. -/

noncomputable section
open MeasureTheory
open scoped BigOperators Interval

namespace MilnorHeat
open Coordinates

/-- The real Fourier heat kernel evaluated at the point `s (e₁-e₂)`.
For doubled coordinates `x = 2μ`, the eigenvalue is `π² energy(x)` and
the character frequency is `(x₁-x₂)/2`. -/
def rootHeatKernel (lattice : Vec → Prop) (t s : ℝ) : ℝ :=
  ∑' x : {x : Vec // lattice x},
    Real.exp (-(Real.pi ^ 2 * t) * (energy x.val : ℝ)) *
      Real.cos ((2 * Real.pi * (((x.val 0 - x.val 1 : ℤ) : ℝ) / 2)) * s)

/-- Integration with respect to arclength around the primitive root geodesic.
Its length is √2 and its unit tangent is (e₁-e₂)/√2. -/
def rootIntegral (lattice : Vec → Prop) (t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..Real.sqrt 2, rootHeatKernel lattice t (r / Real.sqrt 2)

/-- The function `H` in Mohades, Open Problem 6.2, for the root
`e₁-e₂` in both original coordinate systems. -/
def rootDifference (t : ℝ) : ℝ :=
  rootIntegral OriginalLeft t - rootIntegral OriginalRight t

private def rotatedWeight (t : ℝ) (E : ℤ) : ℝ :=
  Real.exp (-(2 * (Real.pi ^ 2 * t)) * (E : ℝ))

private abbrev shortened (P : Word → Prop) (w : Word) : Prop := P w ∧ w 1 = false

/-- Perpendicular vectors have zero second rotated coordinate, so their second
parity bit vanishes as well. -/
private def perpendicularEquiv (P : Word → Prop) :
    {v : {v : Vec // P (bits v)} // v.val 1 = 0} ≃ CodedSlice (shortened P) where
  toFun v := ⟨v.val.val, v.property, v.val.property, by simp [bits, v.property]⟩
  invFun v := ⟨⟨v.val, v.property.2.1⟩, v.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem reindexKernel (A : Vec → Prop) (P : Word → Prop)
    (e : {v : Vec // P (bits v)} ≃ {x : Vec // A x})
    (he : ∀ v, (e v).val = doubled v.val) (t s : ℝ) :
    rootHeatKernel A t s = ∑' v : {v : Vec // P (bits v)},
      rotatedWeight t (energy v.val) * Real.cos ((2 * Real.pi * (v.val 1 : ℝ)) * s) := by
  unfold rootHeatKernel
  rw [← e.tsum_eq]
  apply tsum_congr
  intro v
  rw [he, energy_doubled, root_pairing]
  unfold rotatedWeight
  push_cast
  ring_nf

private theorem rootIntegral_slice (A : Vec → Prop) (P : Word → Prop)
    (e : {v : Vec // P (bits v)} ≃ {x : Vec // A x})
    (he : ∀ v, (e v).val = doubled v.val) {t : ℝ} (ht : 0 < t) :
    rootIntegral A t = Real.sqrt 2 *
      ∑' v : CodedSlice (shortened P), rotatedWeight t (energy v.val) := by
  have hlen : Real.sqrt 2 ≠ 0 := by positivity
  have hw : Summable (fun v : {v : Vec // P (bits v)} => rotatedWeight t (energy v.val)) :=
    (energy_gaussian_summable (c := 2 * (Real.pi ^ 2 * t)) (by positivity)).subtype
      {v | P (bits v)}
  unfold rootIntegral
  rw [intervalIntegral.integral_comp_div (rootHeatKernel A t) hlen]
  simp only [zero_div, div_self hlen, smul_eq_mul]
  apply congrArg (fun z : ℝ => Real.sqrt 2 * z)
  simp_rw [reindexKernel A P e he]
  rw [period_average (fun v : {v : Vec // P (bits v)} => rotatedWeight t (energy v.val))
    (fun v => v.val 1) hw (fun _ => Real.exp_nonneg _)]
  exact (perpendicularEquiv P).tsum_eq (fun v => rotatedWeight t (energy v.val))

/-- In the doubled coordinates of the original lattices `D₈⁺ × D₈⁺` and
`D₁₆⁺`, the two arclength integrals agree at every positive time. -/
theorem milnor_root_integrals_equal {t : ℝ} (ht : 0 < t) :
    rootIntegral OriginalLeft t = rootIntegral OriginalRight t := by
  rw [rootIntegral_slice _ _ leftEquiv.symm (fun _ => rfl) ht,
    rootIntegral_slice _ _ rightEquiv.symm (fun _ => rfl) ht]
  apply congrArg (fun z : ℝ => Real.sqrt 2 * z)
  obtain ⟨d, hd⟩ := shortEquiv_exists
  exact codedSliceTsum_eq (P := shortened LeftCode) (Q := shortened RightCode) d
    (fun w => w.property.2) (fun w => w.property.2) hd (rotatedWeight t)

theorem doubled_root_difference_zero {t : ℝ} (ht : 0 < t) : rootDifference t = 0 := by
  exact sub_eq_zero.mpr (milnor_root_integrals_equal ht)

/-- Spectral heat kernel along the root geodesic of a volume-one flat torus.
The summation runs over all real frequencies pairing integrally with every
spatial lattice vector. -/
def dualRootHeatKernel (spatial : (Site → ℝ) → Prop) (t s : ℝ) : ℝ :=
  ∑' ξ : {ξ : Site → ℝ // Duality.dual spatial ξ},
    Real.exp (-(4 * Real.pi ^ 2 * t) * ∑ i, (ξ.val i) ^ 2) *
      Real.cos ((2 * Real.pi * (ξ.val 0 - ξ.val 1)) * s)

def dualRootIntegral (spatial : (Site → ℝ) → Prop) (t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..Real.sqrt 2, dualRootHeatKernel spatial t (r / Real.sqrt 2)

/-- The difference in Mohades' question, in the original real spatial lattices. -/
def H (t : ℝ) : ℝ :=
  dualRootIntegral Duality.leftSpatial t - dualRootIntegral Duality.rightSpatial t

private theorem halved_energy (v : Vec) :
    (∑ i, ((v i : ℝ) / 2) ^ 2) = (energy v : ℝ) / 4 := by
  calc
    _ = ∑ i, (v i : ℝ) ^ 2 * (1/4 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [← Finset.sum_mul]; simp [energy, div_eq_mul_inv]

private theorem dual_integral_eq (spatial : (Site → ℝ) → Prop) (A : Vec → Prop)
    (e : {x : Vec // A x} ≃ {ξ : Site → ℝ // Duality.dual spatial ξ})
    (he : ∀ x i, (e x).val i = (x.val i : ℝ) / 2) (t : ℝ) :
    dualRootIntegral spatial t = rootIntegral A t := by
  have hk (s : ℝ) : dualRootHeatKernel spatial t s = rootHeatKernel A t s := by
    unfold dualRootHeatKernel rootHeatKernel
    rw [← e.tsum_eq]
    apply tsum_congr
    intro x
    simp_rw [he, halved_energy]
    push_cast
    ring_nf
  unfold dualRootIntegral rootIntegral
  simp_rw [hk]

/-- All positive times are zeros of the root-direction heat-kernel difference.
This statement is about the specific primitive roots in Open Problem 6.2. -/
theorem open_problem_6_2 {t : ℝ} (ht : 0 < t) : H t = 0 := by
  unfold H
  rw [dual_integral_eq _ _ Duality.leftFreqEquiv Duality.leftFreqEquiv_apply,
    dual_integral_eq _ _ Duality.rightFreqEquiv Duality.rightFreqEquiv_apply]
  exact doubled_root_difference_zero ht

#print axioms open_problem_6_2

end MilnorHeat
