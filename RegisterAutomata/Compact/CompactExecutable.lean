import RegisterAutomata.Compact.CompactInteger
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

namespace RegisterAutomata.Compact

def executableSimCodec (q k s : Nat) :
    (Fin q × (Fin k → Fin (s+2))) ≃ Fin (simCount q k s) :=
  ((Equiv.prodCongr (Equiv.refl (Fin q)) finFunctionFinEquiv).trans finProdFinEquiv).trans
    (finCongr (by simp [simCount]))

def executableInputCodec (a s : Nat) : (Fin a × Fin (s+2)) ≃ Fin (inputCount a s) :=
  finProdFinEquiv.trans (finCongr (by simp [inputCount]))

def executableState {q k s : Nat} (d : SimData q k s) : Fin (simCount q k s+1) :=
  (executableSimCodec q k s (d.1,fun i => tagNumber (d.2 i))).succ

def executableStateData {q k s : Nat} : Fin (simCount q k s+1) → Option (SimData q k s) :=
  Fin.cases none (fun j => let d := (executableSimCodec q k s).symm j
    some (d.1,fun i => tagOfNumber (d.2 i)))

def executableLetter {a s : Nat} (d : InputData a s) : Fin (inputCount a s+1) :=
  (executableInputCodec a s (d.1,tagNumber d.2)).succ

def executableLetterData {a s : Nat} : Fin (inputCount a s+1) → Option (InputData a s) :=
  Fin.cases none (fun j => let d := (executableInputCodec a s).symm j
    some (d.1,tagOfNumber d.2))

@[simp] theorem executableStateData_state {q k s : Nat} (d : SimData q k s) :
    executableStateData (executableState d) = some d := by
  simp [executableStateData,executableState]

@[simp] theorem executableLetterData_letter {a s : Nat} (d : InputData a s) :
    executableLetterData (executableLetter d) = some d := by
  simp [executableLetterData,executableLetter]

def liftFinEquiv {n : Nat} (e : Fin n ≃ Fin n) : Fin (n+1) ≃ Fin (n+1) where
  toFun := Fin.cases 0 (fun j => (e j).succ)
  invFun := Fin.cases 0 (fun j => (e.symm j).succ)
  left_inv x := by refine Fin.cases ?_ (fun j => ?_) x <;> simp
  right_inv x := by refine Fin.cases ?_ (fun j => ?_) x <;> simp

noncomputable def executableStateRename (q k s : Nat) :
    Fin (simCount q k s+1) ≃ Fin (simCount q k s+1) :=
  liftFinEquiv ((executableSimCodec q k s).symm.trans (simCodec q k s))

noncomputable def executableLetterRename (a s : Nat) :
    Fin (inputCount a s+1) ≃ Fin (inputCount a s+1) :=
  liftFinEquiv ((executableInputCodec a s).symm.trans (inputCodec a s))

@[simp] theorem executableStateRename_zero (q k s : Nat) : executableStateRename q k s 0 = 0 := rfl
@[simp] theorem executableLetterRename_zero (a s : Nat) : executableLetterRename a s 0 = 0 := rfl

theorem stateData_executable_rename {q k s : Nat} (p : Fin (simCount q k s+1)) :
    stateData (executableStateRename q k s p) = executableStateData p := by
  refine Fin.cases ?_ (fun j => ?_) p
  · rfl
  · simp [executableStateRename,liftFinEquiv,stateData,executableStateData]

theorem letterData_executable_rename {a s : Nat} (x : Fin (inputCount a s+1)) :
    letterData (executableLetterRename a s x) = executableLetterData x := by
  refine Fin.cases ?_ (fun j => ?_) x
  · rfl
  · simp [executableLetterRename,liftFinEquiv,letterData,executableLetterData]

/-- All runtime choices are explicit finite arithmetic and finite equality.
The noncomputable old numbering occurs only in the proof-side renaming. -/
def executableCompile {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) :
    Automaton (inputCount a s+1) (simCount q k s+1) (k+1) 0 where
  initial := 0
  final p := match executableStateData p with
    | none => false
    | some d => A.final d.1
  guard p x t := match executableStateData p, executableLetterData x, executableStateData t with
    | none, none, some d =>
        if d = (A.initial,fun _ => .core spec.zeroAnchor) then singlePrefixGuard k else .neg .truth
    | some old, some input, some new =>
        simulationGuard spec.constantAnchor input.2 old.2 new.2 (A.guard old.1 input.1 new.1)
    | _, _, _ => .neg .truth

theorem executable_guard_rename {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (p t : Fin (simCount q k s+1)) (x : Fin (inputCount a s+1)) :
    (executableCompile spec A).guard p x t =
      (compactCompile spec A).guard (executableStateRename q k s p)
        (executableLetterRename a s x) (executableStateRename q k s t) := by
  simp only [executableCompile,compactCompile,stateData_executable_rename,letterData_executable_rename]
  rfl

theorem executable_final_rename {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (p : Fin (simCount q k s+1)) :
    (executableCompile spec A).final p = (compactCompile spec A).final (executableStateRename q k s p) := by
  simp only [executableCompile,compactCompile,stateData_executable_rename]
  rfl

theorem executable_initial_rename {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) :
    executableStateRename q k s (executableCompile spec A).initial = (compactCompile spec A).initial := rfl

theorem executable_step_rename {D : Type} [LT D] {a q k c s : Nat}
    (spec : Prefix.CoreSpec s c) (A : Automaton a q k c)
    (cs : Fin 0 → D) (u v : Configuration D (simCount q k s+1) (k+1))
    (x : Letter D (inputCount a s+1)) :
    Step (executableCompile spec A) cs u x v ↔
      Step (compactCompile spec A) cs
        (executableStateRename q k s u.1,u.2) (executableLetterRename a s x.1,x.2)
        (executableStateRename q k s v.1,v.2) := by
  simp only [Step,executable_guard_rename]

end RegisterAutomata.Compact
