import RegisterAutomata.PSpace.Lang.Runtime.ListHead
import RegisterAutomata.PSpace.Machine.Cond

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

/-! `tail` of any list: `tail [] = []`.  Pop the opening bracket and look at the
next token; a closing bracket means the list is empty. -/

/-- Pop the top token and record the token below it in the local variable. -/
def tailPeekProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) where
  Label := Unit
  Var := Option VTok
  main := ()
  initial := none
  code _ := .pop .values (fun _ _ => none) (.peek .values (fun _ t => t) .halt)

theorem tailPeek_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (vs : List VTok) (input output : List Bool)
    (env restore copy : List VTok) (depth : List Unit)
    (frames : List (FrameTok P)) :
    machineRun (tailPeekProg P)
      (openFoldStacks P input output env (.listOpen :: vs) restore copy depth frames)
      1 =
    some { l := none, var := vs.head?,
           stk := openFoldStacks P input output env vs restore copy depth frames } := by
  rw [machineRun_succ, machineRun_zero]
  simp [tailPeekProg, startCfg, compile, TM2.step, TM2.stepAux, vmLayout,
    VMKey.Alphabet, openFoldStacks]
  rw [← List.head?_eq_getElem?]
  have hs : Function.update
      (openFoldStacks P input output env (VTok.listOpen :: vs) restore copy depth
        frames) VMKey.values vs =
      openFoldStacks P input output env vs restore copy depth frames := by
    funext key
    cases key <;> first | rfl | simp [Function.update, openFoldStacks]
  exact congrArg (fun st => some
    ({ l := none, var := vs.head?, stk := st } : (compile (tailPeekProg P)).Cfg)) hs

def applyTailProg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) : Prog (vmLayout P) :=
  (tailPeekProg P).cond (fun v => match v with | some VTok.close => true | _ => false)
    (pushValuesTokProg P .listOpen)
    ((moveValueToScratchProg P .copy).seq
      ((clearCopyProg P).seq (pushValuesTokProg P .listOpen)))

def applyTailEmptyTime : Nat := 1 + 1

def applyTailNonemptyTime (a : V) : Nat :=
  1 + ((encodeV a).length + (((encodeV a).reverse.length + 1) + 1))

theorem applyTailEmpty_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (rest env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (applyTailProg P)
      (vmBoundaryStacks P input output env (.list [] :: rest) frames)
      applyTailEmptyTime =
    some { l := none, var := .inr (.inl (pushValuesTokProg P .listOpen).initial),
           stk := vmBoundaryStacks P input output env (.list [] :: rest) frames } := by
  have e : encodeValues (.list [] :: rest) = .listOpen :: .close :: encodeValues rest := by
    simp [encodeV, encodeValues]
  have hp := tailPeek_run P (.close :: encodeValues rest) input output
    (encodeValues env) [] [] [] (encodeFrames P frames)
  have hq := pushValuesTok_run P .listOpen input output (encodeValues env)
    (.close :: encodeValues rest) [] [] [] (encodeFrames P frames)
  rw [vmBoundary_eq_openFold, e]
  exact machineRun_cond_pos _ _ _ _ _ _ _ rfl hp (by simp) hq

theorem applyTailNonempty_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (a : V) (xs rest env : List V) (input output : List Bool)
    (frames : List (Frame P)) :
    machineRun (applyTailProg P)
      (vmBoundaryStacks P input output env (.list (a :: xs) :: rest) frames)
      (applyTailNonemptyTime a) =
    some { l := none,
           var := .inr (.inr
             ((moveValueToScratchProg P .copy).seq
               ((clearCopyProg P).seq (pushValuesTokProg P .listOpen))).initial),
           stk := vmBoundaryStacks P input output env (.list xs :: rest) frames } := by
  have e0 : encodeValues (.list (a :: xs) :: rest) =
      .listOpen :: (encodeV a ++ (encodeValues xs ++ .close :: encodeValues rest)) := by
    simp [encodeV, encodeValues, List.append_assoc]
  have e1 : encodeValues (.list xs :: rest) =
      .listOpen :: (encodeValues xs ++ .close :: encodeValues rest) := by
    simp [encodeV, encodeValues, List.append_assoc]
  obtain ⟨tok0, rest0, ha, htok⟩ : ∃ tok0 rest0, encodeV a = tok0 :: rest0 ∧
      tok0 ≠ VTok.close := by
    cases a with
    | nat n => exact ⟨.natOpen, encodeNatPayload n ++ [.close], by simp [encodeV], by decide⟩
    | list ys => exact ⟨.listOpen, ys.flatMap encodeV ++ [.close], by simp [encodeV], by decide⟩
  have hp := tailPeek_run P
    (encodeV a ++ (encodeValues xs ++ .close :: encodeValues rest)) input output
    (encodeValues env) [] [] [] (encodeFrames P frames)
  have h2 := moveValueToScratch_run P .copy a
    (encodeValues xs ++ .close :: encodeValues rest) input output
    (encodeValues env) [] [] (encodeFrames P frames)
  simp only [scratchRestoreOf, scratchCopyOf, List.append_nil] at h2
  have h3 := clearCopy_run P (encodeV a).reverse input output (encodeValues env)
    (encodeValues xs ++ .close :: encodeValues rest) [] [] (encodeFrames P frames)
  have h4 := pushValuesTok_run P .listOpen input output (encodeValues env)
    (encodeValues xs ++ .close :: encodeValues rest) [] [] []
    (encodeFrames P frames)
  have hsel' : (match (encodeV a ++ (encodeValues xs ++ .close :: encodeValues rest)).head?
      with | some VTok.close => true | _ => false) = false := by
    rw [ha]
    cases tok0 <;> simp_all
  rw [vmBoundary_eq_openFold, vmBoundary_eq_openFold, e0, e1]
  refine machineRun_cond_neg _ _ _ _ _ _ _ rfl hp ?_
    (machineRun_seq _ _ _ _ _ h2 (machineRun_seq _ _ _ _ _ h3 h4))
  simp only []
  rw [ha]
  cases tok0 <;> simp_all

end RegisterAutomata.PSpace.Lang.Runtime
