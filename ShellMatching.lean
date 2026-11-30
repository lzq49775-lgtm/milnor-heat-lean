import HeatNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Instances.Real.Lemmas

/-! Reindexing parity classes of the perpendicular coordinate lattice. -/

namespace MilnorHeat

abbrev Fibre (w : Word) := {v : Vec // v 1 = 0 ∧ bits v = w}
abbrev CodedSlice (P : Word → Prop) := {v : Vec // v 1 = 0 ∧ P (bits v)}

noncomputable def fibreTsum (w : Word) (f : ℤ → ℝ) : ℝ :=
  ∑' v : Fibre w, f (energy v.val)

/-- Match equal colors by cardinality, then fix the distinguished zero site
by a transposition of two sites having color false. -/
private theorem exists_site_perm {w u : Word} (hw : w 1 = false) (hu : u 1 = false)
    (hh : wt w = wt u) :
    ∃ e : Equiv.Perm Site, e 1 = 1 ∧ ∀ i, u (e i) = w i := by
  classical
  have htrue : Fintype.card {i // w i = true} = Fintype.card {i // u i = true} := by
    simpa only [Fintype.card_subtype, wt] using hh
  have equivColour (b : Bool) : {i // w i = b} ≃ {i // u i = b} := by
    apply Fintype.equivOfCardEq
    cases b with
    | true => exact htrue
    | false =>
      have hv : ∀ c : Word, Fintype.card {i // c i = false} =
          Fintype.card Site - Fintype.card {i // c i = true} := by
        intro c
        simpa using Fintype.card_subtype_compl (fun i => c i = true)
      rw [hv w, hv u, htrue]
  let p := Equiv.ofFiberEquiv equivColour
  have hp (i : Site) : u (p i) = w i := Equiv.ofFiberEquiv_map equivColour i
  have hz : u (p 1) = u 1 := (hp 1).trans (hw.trans hu.symm)
  refine ⟨p.trans (Equiv.swap (p 1) 1), by simp, ?_⟩
  intro i
  change u (Equiv.swap (p 1) 1 (p i)) = w i
  rw [← hp i, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, hz]
  · rw [h2, hz]
  · rfl

/-- A coordinate permutation fixes the zero slice and preserves the sum of squares. -/
private def reindexFibre {w u : Word} (e : Equiv.Perm Site) (h1 : e 1 = 1)
    (hbit : ∀ i, u (e i) = w i) : Fibre w ≃ Fibre u where
  toFun v := ⟨fun i => v.val (e.symm i), by
    have h : e.symm 1 = 1 := e.injective (by simpa using h1.symm)
    simpa [h] using v.property.1, by
    funext i
    have h := congrFun v.property.2 (e.symm i)
    exact h.trans (by simpa using (hbit (e.symm i)).symm)⟩
  invFun v := ⟨fun i => v.val (e i), by simpa [h1] using v.property.1, by
    funext i
    exact (congrFun v.property.2 (e i)).trans (hbit i)⟩
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp

theorem exists_fibre_isometry {w u : Word} (hw : w 1 = false) (hu : u 1 = false)
    (hh : wt w = wt u) :
    ∃ e : Fibre w ≃ Fibre u, ∀ v, energy (e v).val = energy v.val := by
  obtain ⟨p, h1, hc⟩ := exists_site_perm hw hu hh
  refine ⟨reindexFibre p h1 hc, fun v => ?_⟩
  exact p.symm.sum_comp (fun i => v.val i ^ 2)

theorem fibreTsum_eq {w u : Word} (hw : w 1 = false) (hu : u 1 = false)
    (hh : wt w = wt u) (f : ℤ → ℝ) : fibreTsum w f = fibreTsum u f := by
  obtain ⟨e, h⟩ := exists_fibre_isometry hw hu hh
  simpa only [fibreTsum, h] using e.tsum_eq (fun v => f (energy v.val))

/-- Decompose a zero-slice vector into its unique word and the associated
integer vector. The inverse forgets the word. -/
def codeDecomposition (P : Word → Prop) :
    CodedSlice P ≃ Σ w : {w // P w}, Fibre w.val where
  toFun v := ⟨⟨bits v.val, v.property.2⟩, ⟨v.val, v.property.1, rfl⟩⟩
  invFun v := ⟨v.2.val, v.2.property.1, v.2.property.2.symm ▸ v.1.property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨w, hw⟩, ⟨v, hv, he⟩⟩
    change bits v = w at he
    subst w
    rfl

theorem sum_fibreTsum (P : Word → Prop) [DecidablePred P] (f : ℤ → ℝ)
    (hs : Summable (fun v : CodedSlice P => f (energy v.val))) :
    ∑' v : CodedSlice P, f (energy v.val) = ∑ w : {w // P w}, fibreTsum w.val f := by
  let e := codeDecomposition P
  have hs' : Summable (fun a : Σ w : {w // P w}, Fibre w.val => f (energy a.2.val)) :=
    (e.symm.summable_iff (f := fun v : CodedSlice P => f (energy v.val))).mpr hs
  calc
    _ = ∑' a : Σ w : {w // P w}, Fibre w.val, f (energy a.2.val) :=
      e.tsum_eq (fun a => f (energy a.2.val))
    _ = _ := by rw [hs'.tsum_sigma, tsum_fintype]; rfl

/-- Reindex the entire countable lattice without splitting a possibly
non-summable real series. -/
theorem codedSliceTsum_eq {P Q : Word → Prop} (d : {w // P w} ≃ {w // Q w})
    (hP : ∀ w : {w // P w}, w.val 1 = false)
    (hQ : ∀ w : {w // Q w}, w.val 1 = false)
    (hd : ∀ w, wt w.val = wt (d w).val) (f : ℤ → ℝ) :
    ∑' v : CodedSlice P, f (energy v.val) = ∑' v : CodedSlice Q, f (energy v.val) := by
  classical
  have he (w : {w // P w}) := exists_fibre_isometry (hP w) (hQ (d w)) (hd w)
  let e (w : {w // P w}) := (he w).choose
  let g := (codeDecomposition P).trans
    ((Equiv.sigmaCongr d e).trans (codeDecomposition Q).symm)
  have hg (v : CodedSlice P) : energy (g v).val = energy v.val :=
    (he ⟨bits v.val, v.property.2⟩).choose_spec ⟨v.val, v.property.1, rfl⟩
  simpa only [hg] using g.tsum_eq (fun v => f (energy v.val))

end MilnorHeat
