import RegisterAutomata.Statement.Encoding
import RegisterAutomata.Wire.WirePool

namespace RegisterAutomata.WireAutomaton

def zeros (k : Nat) : List Nat := (List.range k).map fun _ => 0

theorem zeros_primrec : Primrec zeros :=
  Primrec.list_map Primrec.list_range (Primrec.const 0)

def checkWord (p : Machine × List Letter) : Bool :=
  runCheck ((p.1.2.2,[]),p.1.2.1,(p.1.1.2.2,zeros p.1.1.2.1),
    pool p.1.1.1 p.1.1.2.1 (0 :: p.2.map Prod.snd),p.2)

theorem checkWord_primrec : Primrec checkWord := by
  have hd : Primrec (fun p : Machine × List Letter => p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hq := Primrec.fst.comp hd
  have hk := Primrec.fst.comp (Primrec.snd.comp hd)
  have hi := Primrec.snd.comp (Primrec.snd.comp hd)
  have hf : Primrec (fun p : Machine × List Letter => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have ht : Primrec (fun p : Machine × List Letter => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hv : Primrec (fun p : Machine × List Letter => 0 :: p.2.map Prod.snd) :=
    Primrec.list_cons.comp (Primrec.const 0)
      (Primrec.list_map Primrec.snd (Primrec.snd.comp Primrec.snd))
  exact runCheck_primrec.comp
    ((ht.pair (Primrec.const [])).pair
      (hf.pair ((hi.pair (zeros_primrec.comp hk)).pair
        ((pool_primrec.comp (hq.pair (hk.pair hv))).pair Primrec.snd))))

theorem checkWord_computable : Computable checkWord := checkWord_primrec.to_comp

def encodeMachine {a q k : Nat} (A : Automaton a q k 0) : Machine :=
  ((q,k,A.initial.val),List.ofFn A.final,encodeTable A)

def nativeWordValues {a : Nat} (word : List (RegisterAutomata.Letter Nat a)) :
    Fin (word.length+1) → Nat :=
  Fin.cases 0 (fun i => (word.get i).2)

theorem nativeWordValues_list {a : Nat} (word : List (RegisterAutomata.Letter Nat a)) :
    List.ofFn (nativeWordValues word) = 0 :: word.map Prod.snd := by
  simp only [nativeWordValues, List.ofFn_succ, Fin.cases_zero, Fin.cases_succ]
  congr 1
  exact List.ofFn_getElem_eq_map word Prod.snd

def rankCheckWord {a q k : Nat} (A : Automaton a q k 0)
    (word : List (RegisterAutomata.Letter Nat a)) : Bool :=
  rankSearch A Fin.elim0 (allConfigurations q k (word.length+1) (nativeWordValues word))
    (A.initial,fun _ => 0) word

theorem checkWord_encoded {a q k : Nat} (A : Automaton a q k 0)
    (word : List (RegisterAutomata.Letter Nat a)) :
    checkWord (encodeMachine A,word.map letter) = rankCheckWord A word := by
  have hvalues : 0 :: (word.map letter).map Prod.snd =
      List.ofFn (nativeWordValues word) := by
    rw [nativeWordValues_list, List.map_map]
    rfl
  have hz : zeros k = List.ofFn (fun _ : Fin k => (0 : Nat)) := by
    simp [zeros]
  have hs : (A.initial,fun _ => (0 : Nat)) ∈
      allConfigurations q k (word.length+1) (nativeWordValues word) := by
    apply mem_allConfigurations
    intro i
    exact ⟨0,rfl⟩
  unfold checkWord encodeMachine rankCheckWord
  dsimp only
  rw [hvalues, pool_allConfigurations, hz]
  have hh := runCheck_encoded A (Fin.elim0 : Fin 0 → Nat)
    (allConfigurations q k (word.length+1) (nativeWordValues word))
    (A.initial,fun _ => 0) hs word
  simpa [cfg] using hh

end RegisterAutomata.WireAutomaton
