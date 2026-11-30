import CodeCertificate

namespace MilnorHeat

/-- The length-sixteen word has weight between zero and sixteen. -/
def weightIndex (w : Word) : Fin 17 :=
  ⟨wt w, by
    have h := (Finset.univ.filter (fun i : Site => w i = true)).card_le_univ
    simpa [wt, Nat.lt_succ_iff] using h⟩

def multiplicity (n : Fin 17) : ℕ :=
  if n = 0 then 1 else if n = 4 then 21 else if n = 8 then 99
  else if n = 12 then 7 else 0

private abbrev WeightClass (g : Seed → Word) (n : Fin 17) :=
  {s : Seed // weightIndex (g s) = n}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- A finite kernel certificate for every coefficient of both weight enumerators. -/
theorem weight_histograms : ∀ n : Fin 17,
    Fintype.card (WeightClass leftWord n) = multiplicity n ∧
    Fintype.card (WeightClass rightWord n) = multiplicity n := by decide

theorem shortEquiv_exists : ∃ d : Short LeftCode ≃ Short RightCode,
    ∀ w, wt w.val = wt (d w).val := by
  let e (n : Fin 17) : WeightClass leftWord n ≃ WeightClass rightWord n :=
    Fintype.equivOfCardEq ((weight_histograms n).1.trans (weight_histograms n).2.symm)
  let p := Equiv.ofFiberEquiv e
  refine ⟨leftSeedEquiv.symm.trans (p.trans rightSeedEquiv), ?_⟩
  intro w
  let s := leftSeedEquiv.symm w
  have hs : (leftSeedEquiv s).val = w.val :=
    congrArg Subtype.val (leftSeedEquiv.apply_symm_apply w)
  have hp := congrArg Fin.val (Equiv.ofFiberEquiv_map e s)
  change wt (rightWord (p s)) = wt (leftWord s) at hp
  change wt w.val = wt (rightWord (p s))
  exact (congrArg wt hs).symm.trans hp.symm

end MilnorHeat
