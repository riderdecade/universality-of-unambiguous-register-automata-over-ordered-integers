import RegisterAutomata.Statement.Encoding
import RegisterAutomata.Wire.WireRunCorrect

namespace RegisterAutomata.WireAutomaton

def cfg {q k : Nat} (s : Configuration Nat q k) : Cfg :=
  (s.1.val, List.ofFn s.2)

def letter {a : Nat} (x : RegisterAutomata.Letter Nat a) : Letter := (x.1.val,x.2)

theorem getGuard_encodeTable {a q k c : Nat} (A : Automaton a q k c)
    (s t : Fin q) (x : Fin a) :
    getGuard (encodeTable A) s.val x.val t.val =
      PostfixGuard.compile PostfixGuard.slots (A.guard s x t) := by
  simp [getGuard, encodeTable]

theorem cfg_injective {q k : Nat} : Function.Injective (@cfg q k) := by
  intro s t h
  have hc : s.1 = t.1 := Fin.ext (congrArg Prod.fst h)
  have hv : s.2 = t.2 := by
    funext i
    have he := congrArg (fun p : Cfg => p.2[i.val]?) h
    simpa [cfg] using he
  exact Prod.ext hc hv

theorem enabled_encoded {a q k c : Nat} (A : Automaton a q k c)
    (constants : Fin c → Nat) (x : RegisterAutomata.Letter Nat a)
    (s t : Configuration Nat q k) :
    enabled ((encodeTable A,List.ofFn constants),letter x,cfg s,cfg t) =
      PostfixGuard.check constants x.2 s.2 t.2 (A.guard s.1 x.1 t.1) := by
  unfold enabled
  change PostfixGuard.execute
    (PostfixGuard.layout constants x.2 s.2 t.2,
      getGuard (encodeTable A) s.1.val x.1.val t.1.val) = _
  rw [getGuard_encodeTable, PostfixGuard.execute_compile]

def rankSearch {a q k c : Nat} (A : Automaton a q k c)
    (constants : Fin c → Nat) (allowed : List (Configuration Nat q k))
    (initial : Configuration Nat q k) (word : List (RegisterAutomata.Letter Nat a)) : Bool :=
  @finiteRunCheck Nat PostfixGuard.valueLT inferInstance PostfixGuard.valueDecidableLT
    a q k c A constants allowed initial word

theorem search_encoded {a q k c : Nat} (A : Automaton a q k c)
    (constants : Fin c → Nat) (allowed : List (Configuration Nat q k))
    (s : Configuration Nat q k) (word : List (RegisterAutomata.Letter Nat a)) :
    search (encodeTable A,List.ofFn constants) (List.ofFn A.final) (allowed.map cfg)
      (cfg s) (word.map letter) = rankSearch A constants allowed s word := by
  induction word generalizing s with
  | nil => simp [search, rankSearch, finiteRunCheck, cfg]
  | cons x word ih =>
    simp only [List.map_cons, search, List.any_map]
    change allowed.any (fun t =>
      enabled ((encodeTable A,List.ofFn constants),letter x,cfg s,cfg t) &&
        search (encodeTable A,List.ofFn constants) (List.ofFn A.final) (allowed.map cfg)
          (cfg t) (word.map letter)) =
      allowed.any (fun t => PostfixGuard.check constants x.2 s.2 t.2 (A.guard s.1 x.1 t.1) &&
        rankSearch A constants allowed t word)
    congr 1
    funext t
    rw [enabled_encoded, ih]

/-- The primitive-recursive wire runtime implements the existing finiteRunCheck,
    with its actual full guard grammar and finite pool; no guessed register is omitted. -/
theorem runCheck_encoded {a q k c : Nat} (A : Automaton a q k c)
    (constants : Fin c → Nat) (allowed : List (Configuration Nat q k))
    (s : Configuration Nat q k) (hs : s ∈ allowed) (word : List (RegisterAutomata.Letter Nat a)) :
    runCheck ((encodeTable A,List.ofFn constants),List.ofFn A.final,cfg s,
      allowed.map cfg,word.map letter) = rankSearch A constants allowed s word := by
  rw [runCheck_eq_search _ _ _ _ (List.mem_map.mpr ⟨s,hs,rfl⟩), search_encoded]

end RegisterAutomata.WireAutomaton
