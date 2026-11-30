import HeatNotation
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! The real Fourier expansion of the torus heat kernel along a closed geodesic.
The parameter on the geodesic runs from zero to one. Arclength integration
therefore requires a further factor equal to the geodesic length. -/

noncomputable section
open MeasureTheory
open scoped BigOperators Interval

namespace MilnorHeat

theorem integral_integer_cos (n : ℤ) :
    (∫ s in (0 : ℝ)..1, Real.cos ((2 * Real.pi * (n : ℝ)) * s)) =
      if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hc : 2 * Real.pi * (n : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hn'
    have hsin : Real.sin (2 * Real.pi * (n : ℝ)) = 0 := by
      have heq : 2 * Real.pi * (n : ℝ) = ((2 * n : ℤ) : ℝ) * Real.pi := by
        push_cast
        ring
      rw [heq, Real.sin_int_mul_pi]
    simp [hn, intervalIntegral.integral_comp_mul_left Real.cos hc,
      integral_cos, hsin]

/-- Period averaging projects an absolutely summable real cosine series onto
the frequencies orthogonal to the direction of traversal. -/
theorem period_average {ι : Type*} [Countable ι] (weight : ι → ℝ)
    (freq : ι → ℤ) (hw : Summable weight) (hn : ∀ i, 0 ≤ weight i) :
    (∫ s in (0 : ℝ)..1,
      ∑' i, weight i * Real.cos ((2 * Real.pi * (freq i : ℝ)) * s)) =
    ∑' i : {i // freq i = 0}, weight i.val := by
  classical
  let F := fun (i : ι) (s : ℝ) =>
    weight i * Real.cos ((2 * Real.pi * (freq i : ℝ)) * s)
  have hbound (i : ι) (s : ℝ) : ‖F i s‖ ≤ weight i := by
    simp only [F, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hn i)]
    exact mul_le_of_le_one_right (hn i) (Real.abs_cos_le_one _)
  have hs (s : ℝ) : Summable fun i => F i s :=
    Summable.of_norm_bounded weight hw (fun i => hbound i s)
  have hsum : HasSum (fun i => ∫ s in (0 : ℝ)..1, F i s)
      (∫ s in (0 : ℝ)..1, ∑' i, F i s) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun i _ => weight i)
    · intro i
      exact (show Continuous (F i) by dsimp [F]; fun_prop).aestronglyMeasurable
    · exact fun i => Filter.Eventually.of_forall (fun s _ => hbound i s)
    · exact Filter.Eventually.of_forall (fun _ _ => hw)
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall (fun s _ => (hs s).hasSum)
  change (∫ s in (0 : ℝ)..1, ∑' i, F i s) = _
  rw [← hsum.tsum_eq]
  calc
    _ = ∑' i, ({i | freq i = 0} : Set ι).indicator weight i := by
      apply tsum_congr
      intro i
      simp only [F, intervalIntegral.integral_const_mul, integral_integer_cos]
      by_cases h : freq i = 0 <;> simp [Set.indicator, h]
    _ = _ := (tsum_subtype {i | freq i = 0} weight).symm

/-- Absolute convergence on the one-dimensional frequency lattice. -/
theorem integer_gaussian_summable {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) := by
    apply (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc)).of_nonneg_of_le
      (fun _ => Real.exp_nonneg _)
    intro n
    apply Real.exp_le_exp.mpr
    have hsq : (n : ℝ) ≤ (n : ℝ)^2 := by
      cases n with
      | zero => norm_num
      | succ k =>
        push_cast
        nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hsq)]
  apply Summable.of_nat_of_neg
  · simpa using hnat
  · simpa using hnat

/-- Product convergence, in every finite dimension. -/
theorem coordinate_gaussian_summable (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun k : Fin d → ℤ => Real.exp (-c * ∑ i, (k i : ℝ) ^ 2)) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    apply (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).summable_iff.mp
    have h := (integer_gaussian_summable hc).mul_of_nonneg ih
      (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
    apply h.congr
    intro k
    simp [Function.comp_def, Fin.consEquiv, Fin.sum_univ_succ, mul_add, Real.exp_add]

theorem energy_gaussian_summable {c : ℝ} (hc : 0 < c) :
    Summable (fun v : Vec => Real.exp (-c * (energy v : ℝ))) := by
  simpa [energy] using coordinate_gaussian_summable 16 hc

end MilnorHeat
