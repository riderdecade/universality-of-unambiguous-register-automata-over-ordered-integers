import RegisterAutomata.Wire.WireDenseRun
import RegisterAutomata.Computability.FiniteEnumerationComputable

namespace RegisterAutomata.WireAutomaton

def pool (q k : Nat) (values : List Nat) : List Cfg :=
  (List.range q).flatMap fun s =>
    (FiniteEnumerationComputable.tuples values k).map fun v => (s,v)

theorem pool_primrec : Primrec (fun p : Nat × Nat × List Nat => pool p.1 p.2.1 p.2.2) := by
  have hv : Primrec (fun p : Nat × Nat × List Nat =>
      FiniteEnumerationComputable.tuples p.2.2 p.2.1) :=
    FiniteEnumerationComputable.tuples_primrec.comp
      (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
  have hm : Primrec₂ (fun (p : Nat × Nat × List Nat) (s : Nat) =>
      (FiniteEnumerationComputable.tuples p.2.2 p.2.1).map fun v => (s,v)) :=
    Primrec.list_map (hv.comp Primrec.fst)
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  exact Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst) hm

theorem tuples_allValuations (k n : Nat) (values : Fin n → Nat) :
    FiniteEnumerationComputable.tuples (List.ofFn values) k =
      (allValuations k n).map (fun v => List.ofFn (values ∘ v)) := by
  induction k with
  | zero => simp [FiniteEnumerationComputable.tuples, allValuations]
  | succ k ih =>
    rw [FiniteEnumerationComputable.tuples, ih]
    simp only [FiniteEnumerationComputable.extend, allValuations,
      List.map_flatMap, List.map_map, List.ofFn_succ, Function.comp_def]
    rw [List.ofFn_eq_map (f := values)]
    simp only [List.flatMap_map, Fin.cases_zero, Fin.cases_succ]

theorem pool_allConfigurations (q k n : Nat) (values : Fin n → Nat) :
    pool q k (List.ofFn values) = (allConfigurations q k n values).map cfg := by
  rw [pool, tuples_allValuations]
  simp only [allConfigurations, List.map_flatMap, List.map_map, cfg, Function.comp_def]
  have hr : (List.finRange q).map Fin.val = List.range q := by
    apply List.ext_getElem <;> simp
  rw [← hr]
  simp only [List.flatMap_map]

end RegisterAutomata.WireAutomaton
