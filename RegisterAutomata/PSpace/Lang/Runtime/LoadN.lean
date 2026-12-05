import RegisterAutomata.PSpace.Lang.Runtime.Load0
import RegisterAutomata.PSpace.Machine.Seq

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

inductive MoveTopValueLabel
  | scan
  deriving Fintype, DecidableEq

structure MoveTopValueVar where
  tok : Option VTok
  nonempty : Bool
  deriving Fintype, DecidableEq, Inhabited

private def moveTopValueInit : MoveTopValueVar := ⟨none, false⟩
private def MoveTopValueVar.isOpen (v : MoveTopValueVar) : Bool :=
  decide (v.tok = some .natOpen ∨ v.tok = some .listOpen)
private def MoveTopValueVar.isClose (v : MoveTopValueVar) : Bool :=
  decide (v.tok = some .close)

def moveTopValueProg : Prog dataLayout where
  Label := MoveTopValueLabel
  Var := MoveTopValueVar
  main := .scan
  initial := moveTopValueInit
  code
    | .scan =>
        TM2.Stmt.peek DataKey.env (fun _ a => ⟨a, a.isSome⟩)
          (TM2.Stmt.branch (fun v => v.tok.isSome)
            (TM2.Stmt.branch MoveTopValueVar.isOpen
              (TM2.Stmt.pop DataKey.env (fun v _ => v)
                (TM2.Stmt.push DataKey.restore (fun v => v.tok.getD .close)
                  (TM2.Stmt.push DataKey.depth (fun _ => ())
                    (TM2.Stmt.load (fun _ => moveTopValueInit)
                      (TM2.Stmt.goto fun _ => .scan)))))
              (TM2.Stmt.branch MoveTopValueVar.isClose
                (TM2.Stmt.pop DataKey.env (fun v _ => v)
                  (TM2.Stmt.push DataKey.restore (fun v => v.tok.getD .close)
                    (TM2.Stmt.pop DataKey.depth (fun v _ => v)
                      (TM2.Stmt.peek DataKey.depth
                        (fun v a => ⟨v.tok, a.isSome⟩)
                        (TM2.Stmt.branch (fun v => v.nonempty)
                          (TM2.Stmt.load (fun _ => moveTopValueInit)
                            (TM2.Stmt.goto fun _ => .scan))
                          (TM2.Stmt.load (fun _ => moveTopValueInit) TM2.Stmt.halt))))))
                (TM2.Stmt.pop DataKey.env (fun v _ => v)
                  (TM2.Stmt.push DataKey.restore (fun v => v.tok.getD .close)
                    (TM2.Stmt.load (fun _ => moveTopValueInit)
                      (TM2.Stmt.goto fun _ => .scan))))))
            TM2.Stmt.halt)

def moveTopValueStacks (env values restore : List VTok) (depth : List Unit) :
    Stacks dataLayout
  | .env => env
  | .values => values
  | .restore => restore
  | .depth => depth
  | .input | .output | .copy => []

abbrev MoveTopValueCfg := (compile moveTopValueProg).Cfg

def moveTopValueCfg (l : Option MoveTopValueLabel) (env values restore : List VTok)
    (depth : List Unit) : MoveTopValueCfg where
  l := l
  var := moveTopValueInit
  stk := moveTopValueStacks env values restore depth

private theorem step_open (t : VTok) (ht : t = .natOpen ∨ t = .listOpen)
    (env values restore : List VTok) (depth : List Unit) :
    (compile moveTopValueProg).step
      (moveTopValueCfg (some .scan) (t :: env) values restore depth) =
    some (moveTopValueCfg (some .scan) env values (t :: restore) (() :: depth)) := by
  rcases ht with rfl | rfl <;>
    simp [moveTopValueProg, moveTopValueCfg, moveTopValueStacks, moveTopValueInit,
      MoveTopValueVar.isOpen, MoveTopValueVar.isClose, compile, dataLayout,
      DataKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext k <;> cases k <;> rfl

private theorem step_bit (b : Bool) (env values restore : List VTok)
    (depth : List Unit) :
    (compile moveTopValueProg).step
      (moveTopValueCfg (some .scan) (.bit b :: env) values restore depth) =
    some (moveTopValueCfg (some .scan) env values (.bit b :: restore) depth) := by
  simp [moveTopValueProg, moveTopValueCfg, moveTopValueStacks, moveTopValueInit,
    MoveTopValueVar.isOpen, MoveTopValueVar.isClose, compile, dataLayout,
    DataKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext k
  cases k <;> rfl

private theorem step_close_nested (env values restore : List VTok) (depth : List Unit) :
    (compile moveTopValueProg).step
      (moveTopValueCfg (some .scan) (.close :: env) values restore (() :: () :: depth)) =
    some (moveTopValueCfg (some .scan) env values (.close :: restore) (() :: depth)) := by
  simp [moveTopValueProg, moveTopValueCfg, moveTopValueStacks, moveTopValueInit,
    MoveTopValueVar.isOpen, MoveTopValueVar.isClose, compile, dataLayout,
    DataKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext k
  cases k <;> rfl

private theorem step_close_root (env values restore : List VTok) :
    (compile moveTopValueProg).step
      (moveTopValueCfg (some .scan) (.close :: env) values restore [()]) =
    some (moveTopValueCfg none env values (.close :: restore) []) := by
  simp [moveTopValueProg, moveTopValueCfg, moveTopValueStacks, moveTopValueInit,
    MoveTopValueVar.isOpen, MoveTopValueVar.isClose, compile, dataLayout,
    DataKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext k
  cases k <;> rfl

def moveTopValueRunFrom (c : MoveTopValueCfg) (n : Nat) : Option MoveTopValueCfg :=
  (fun o => o.bind (compile moveTopValueProg).step)^[n] (some c)

private theorem runFrom_one {a b : MoveTopValueCfg}
    (h : (compile moveTopValueProg).step a = some b) :
    moveTopValueRunFrom a 1 = some b := by
  simpa [moveTopValueRunFrom] using h

private theorem runFrom_add {a b c : MoveTopValueCfg} {n m : Nat}
    (h₁ : moveTopValueRunFrom a n = some b)
    (h₂ : moveTopValueRunFrom b m = some c) :
    moveTopValueRunFrom a (n + m) = some c := by
  rw [moveTopValueRunFrom, Nat.add_comm, Function.iterate_add_apply]
  rw [show (fun o => o.bind (compile moveTopValueProg).step)^[n] (some a) = some b by
    simpa [moveTopValueRunFrom] using h₁]
  simpa [moveTopValueRunFrom] using h₂

private theorem scanBits (bs : List Bool) (tail values restore : List VTok)
    (depth : List Unit) :
    moveTopValueRunFrom
      (moveTopValueCfg (some .scan) (bs.map VTok.bit ++ tail) values restore (() :: depth))
      bs.length =
    some (moveTopValueCfg (some .scan) tail values
      ((bs.map VTok.bit).reverse ++ restore) (() :: depth)) := by
  induction bs generalizing restore with
  | nil => simp [moveTopValueRunFrom, moveTopValueCfg]
  | cons b bs ih =>
      simp only [List.map_cons, List.cons_append, List.length_cons]
      rw [show bs.length + 1 = 1 + bs.length by omega]
      apply runFrom_add
      · exact runFrom_one (step_bit b _ _ _ _)
      · simpa [List.reverse_cons, List.append_assoc] using ih (.bit b :: restore)

mutual
  private theorem scanV_nested (v : V) (tail values restore : List VTok)
      (depth : List Unit) :
      moveTopValueRunFrom
        (moveTopValueCfg (some .scan) (encodeV v ++ tail) values restore (() :: depth))
        (encodeV v).length =
      some (moveTopValueCfg (some .scan) tail values
        ((encodeV v).reverse ++ restore) (() :: depth)) := by
    cases v with
    | nat n =>
        have ho := runFrom_one (step_open .natOpen (Or.inl rfl)
          (encodeNatPayload n ++ .close :: tail) values restore (() :: depth))
        have hb := scanBits (BinaryCodec.writeNat n) (.close :: tail) values
          (.natOpen :: restore) (() :: depth)
        have hc := runFrom_one (step_close_nested tail values
          ((encodeNatPayload n).reverse ++ .natOpen :: restore) depth)
        have h := runFrom_add ho (runFrom_add hb hc)
        simpa [encodeV, encodeNatPayload, List.reverse_append, List.append_assoc,
          Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
    | list xs =>
        have ho := runFrom_one (step_open .listOpen (Or.inr rfl)
          (xs.flatMap encodeV ++ .close :: tail) values restore (() :: depth))
        have hv := scanValues_nested xs (.close :: tail) values
          (.listOpen :: restore) (() :: depth)
        have hc := runFrom_one (step_close_nested tail values
          ((xs.flatMap encodeV).reverse ++ .listOpen :: restore) depth)
        have h := runFrom_add ho (runFrom_add hv hc)
        simpa [encodeV, List.reverse_append, List.append_assoc,
          Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

  private theorem scanValues_nested (xs : List V) (tail values restore : List VTok)
      (depth : List Unit) :
      moveTopValueRunFrom
        (moveTopValueCfg (some .scan) (xs.flatMap encodeV ++ tail) values restore (() :: depth))
        (xs.flatMap encodeV).length =
      some (moveTopValueCfg (some .scan) tail values
        ((xs.flatMap encodeV).reverse ++ restore) (() :: depth)) := by
    cases xs with
    | nil => simp [moveTopValueRunFrom, moveTopValueCfg]
    | cons v vs =>
        simp only [List.flatMap_cons, List.length_append]
        apply runFrom_add
        · simpa [List.append_assoc] using
            scanV_nested v (vs.flatMap encodeV ++ tail) values restore depth
        · simpa [List.reverse_append, List.append_assoc] using
            scanValues_nested vs tail values ((encodeV v).reverse ++ restore) depth
end

private theorem scanV_root (v : V) (tail values restore : List VTok) :
    moveTopValueRunFrom
      (moveTopValueCfg (some .scan) (encodeV v ++ tail) values restore [])
      (encodeV v).length =
    some (moveTopValueCfg none tail values ((encodeV v).reverse ++ restore) []) := by
  cases v with
  | nat n =>
      have ho := runFrom_one (step_open .natOpen (Or.inl rfl)
        (encodeNatPayload n ++ .close :: tail) values restore [])
      have hb := scanBits (BinaryCodec.writeNat n) (.close :: tail) values
        (.natOpen :: restore) []
      have hc := runFrom_one (step_close_root tail values
        ((encodeNatPayload n).reverse ++ .natOpen :: restore))
      have h := runFrom_add ho (runFrom_add hb hc)
      simpa [encodeV, encodeNatPayload, List.reverse_append, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  | list xs =>
      have ho := runFrom_one (step_open .listOpen (Or.inr rfl)
        (xs.flatMap encodeV ++ .close :: tail) values restore [])
      have hv := scanValues_nested xs (.close :: tail) values (.listOpen :: restore) []
      have hc := runFrom_one (step_close_root tail values
        ((xs.flatMap encodeV).reverse ++ .listOpen :: restore))
      have h := runFrom_add ho (runFrom_add hv hc)
      simpa [encodeV, List.reverse_append, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

theorem moveTopValue_run (v : V) (env values restore : List VTok) :
    machineRun moveTopValueProg
      (moveTopValueStacks (encodeV v ++ env) values restore [])
      (encodeV v).length =
    some (haltCfg moveTopValueProg
      (moveTopValueStacks env values ((encodeV v).reverse ++ restore) [])) := by
  change moveTopValueRunFrom
    (moveTopValueCfg (some .scan) (encodeV v ++ env) values restore [])
    (encodeV v).length = _
  exact scanV_root v env values restore

theorem moveTopValue_run_after_halt (v : V) (env values restore : List VTok) :
    machineRun moveTopValueProg
      (moveTopValueStacks (encodeV v ++ env) values restore [])
      ((encodeV v).length + 1) = none := by
  rw [machineRun_succ, moveTopValue_run]
  rfl

private theorem total_dataLayout_eq_moveTop (s : Stacks dataLayout) :
    total dataLayout s =
      (s .input).length + (s .output).length + (s .env).length +
        (s .values).length + (s .restore).length + (s .copy).length +
        (s .depth).length := by
  classical
  have huniv : (@Finset.univ DataKey dataLayout.fintypeK : Finset DataKey) =
      {.input, .output, .env, .values, .restore, .copy, .depth} := by
    ext k
    cases k <;> decide
  simp [total, huniv, dataLayout]
  omega

private theorem moveTopValue_step_growth {c c' : MoveTopValueCfg}
    (h : (compile moveTopValueProg).step c = some c') :
    total dataLayout c'.stk ≤ total dataLayout c.stk + 1 := by
  rcases c with ⟨l, var, s⟩
  change Stacks dataLayout at s
  cases l with
  | none => simp [Turing.TM2.step] at h
  | some l =>
      cases l
      cases he : s DataKey.env with
      | nil =>
          simp [moveTopValueProg, compile, dataLayout, DataKey.Alphabet,
            Turing.TM2.step, Turing.TM2.stepAux, he] at h
          have hc := Option.some.inj h
          subst c'
          exact Nat.le_add_right _ _
      | cons t ts =>
          cases t with
          | natOpen =>
              simp [moveTopValueProg, compile, dataLayout, DataKey.Alphabet,
                MoveTopValueVar.isOpen, MoveTopValueVar.isClose,
                Turing.TM2.step, Turing.TM2.stepAux, he] at h
              have hc := Option.some.inj h
              subst c'
              rw [total_dataLayout_eq_moveTop, total_dataLayout_eq_moveTop]
              simp [Function.update, he]
              dsimp only [List.length]
              omega
          | listOpen =>
              simp [moveTopValueProg, compile, dataLayout, DataKey.Alphabet,
                MoveTopValueVar.isOpen, MoveTopValueVar.isClose,
                Turing.TM2.step, Turing.TM2.stepAux, he] at h
              have hc := Option.some.inj h
              subst c'
              rw [total_dataLayout_eq_moveTop, total_dataLayout_eq_moveTop]
              simp [Function.update, he]
              dsimp only [List.length]
              omega
          | bit b =>
              simp [moveTopValueProg, compile, dataLayout, DataKey.Alphabet,
                MoveTopValueVar.isOpen, MoveTopValueVar.isClose,
                Turing.TM2.step, Turing.TM2.stepAux, he] at h
              have hc := Option.some.inj h
              subst c'
              rw [total_dataLayout_eq_moveTop, total_dataLayout_eq_moveTop]
              simp [Function.update, he]
              dsimp only [List.length]
              omega
          | close =>
              cases hd : s DataKey.depth with
              | nil =>
                  simp [moveTopValueProg, compile, dataLayout, DataKey.Alphabet,
                    MoveTopValueVar.isOpen, MoveTopValueVar.isClose,
                    Turing.TM2.step, Turing.TM2.stepAux, he, hd] at h
                  have hc := Option.some.inj h
                  subst c'
                  rw [total_dataLayout_eq_moveTop, total_dataLayout_eq_moveTop]
                  simp [Function.update, he, hd]
                  dsimp only [List.length]
                  omega
              | cons u us =>
                  cases us with
                  | nil =>
                      simp [moveTopValueProg, compile, dataLayout, DataKey.Alphabet,
                        MoveTopValueVar.isOpen, MoveTopValueVar.isClose,
                        Turing.TM2.step, Turing.TM2.stepAux, he, hd] at h
                      have hc := Option.some.inj h
                      subst c'
                      rw [total_dataLayout_eq_moveTop, total_dataLayout_eq_moveTop]
                      simp [Function.update, he, hd]
                      dsimp only [List.length]
                      omega
                  | cons u' us =>
                      simp [moveTopValueProg, compile, dataLayout, DataKey.Alphabet,
                        MoveTopValueVar.isOpen, MoveTopValueVar.isClose,
                        Turing.TM2.step, Turing.TM2.stepAux, he, hd] at h
                      have hc := Option.some.inj h
                      subst c'
                      rw [total_dataLayout_eq_moveTop, total_dataLayout_eq_moveTop]
                      simp [Function.update, he, hd]
                      dsimp only [List.length]
                      omega

private theorem moveTopValue_total_at (v : V) (env values restore : List VTok)
    (u : Nat) (c : MoveTopValueCfg)
    (hrun : machineRun moveTopValueProg
      (moveTopValueStacks (encodeV v ++ env) values restore []) u = some c) :
    total dataLayout c.stk ≤
      total dataLayout (moveTopValueStacks (encodeV v ++ env) values restore []) + u := by
  induction u generalizing c with
  | zero =>
      rw [machineRun_zero] at hrun
      have hc := Option.some.inj hrun
      subst c
      simp [startCfg]
  | succ u ih =>
      rw [machineRun_succ] at hrun
      cases hp : machineRun moveTopValueProg
          (moveTopValueStacks (encodeV v ++ env) values restore []) u with
      | none => simp [hp] at hrun
      | some d =>
          have hstep : (compile moveTopValueProg).step d = some c := by
            simpa [hp] using hrun
          have hg := moveTopValue_step_growth hstep
          have hi := ih d hp
          omega

theorem moveTopValue_exec (v : V) (env values restore : List VTok) :
    Exec moveTopValueProg
      (moveTopValueStacks (encodeV v ++ env) values restore [])
      (moveTopValueStacks env values ((encodeV v).reverse ++ restore) [])
      (encodeV v).length
      (total dataLayout (moveTopValueStacks (encodeV v ++ env) values restore []) +
        (encodeV v).length) := by
  constructor
  · exact moveTopValue_run v env values restore
  · intro u c hrun
    have hu : u ≤ (encodeV v).length := by
      by_contra hnot
      have hnone := machineRun_none_of_le moveTopValueProg
        (moveTopValueStacks (encodeV v ++ env) values restore [])
        (t := (encodeV v).length + 1) (u := u)
        (moveTopValue_run_after_halt v env values restore) (by omega)
      rw [hrun] at hnone
      contradiction
    exact (moveTopValue_total_at v env values restore u c hrun).trans (by omega)

/-- Static finite program for loading de Bruijn index `i`.  The program contains
exactly `i` move-top stages followed by the existing load-zero stage. -/
def loadProg : Nat → Prog dataLayout
  | 0 => load0Prog
  | i + 1 => Prog.seq moveTopValueProg (loadProg i)

private theorem moveTopValueStacks_eq_load0Stacks
    (env values restore : List VTok) (depth : List Unit) :
    moveTopValueStacks env values restore depth =
      load0Stacks env values restore [] depth := by
  funext k
  cases k <;> rfl

private theorem dataStacks_eq_load0Stacks (env values : List V) :
    dataStacks [] [] env values [] [] 0 =
      load0Stacks (encodeValues env) (encodeValues values) [] [] [] := by
  funext k
  cases k <;> rfl

private theorem total_load0Stacks (env values restore copy : List VTok)
    (depth : List Unit) :
    total dataLayout (load0Stacks env values restore copy depth) =
      env.length + values.length + restore.length + copy.length + depth.length := by
  rw [total_dataLayout_eq_moveTop]
  simp [load0Stacks]
  rfl

private theorem loadProg_run_restore (pre : List V) (v : V)
    (tail values restore : List VTok) :
    machineRun (loadProg pre.length)
      (load0Stacks (encodeValues pre ++ encodeV v ++ tail) values restore [] [])
      (2 * encodedValuesSize pre + 3 * (encodeV v).length + restore.length + 2) =
    some (haltCfg (loadProg pre.length)
      (load0Stacks (restore.reverse ++ encodeValues pre ++ encodeV v ++ tail)
        (encodeV v ++ values) [] [] [])) := by
  induction pre generalizing restore with
  | nil =>
      simpa [loadProg, encodedValuesSize] using
        load0_machineRun_restore v tail values restore
  | cons a pre ih =>
      have hm : machineRun moveTopValueProg
          (moveTopValueStacks
            (encodeV a ++ encodeValues pre ++ encodeV v ++ tail) values restore [])
          (encodeV a).length =
          some (haltCfg moveTopValueProg
            (moveTopValueStacks
              (encodeValues pre ++ encodeV v ++ tail) values
              ((encodeV a).reverse ++ restore) [])) := by
        simpa [List.append_assoc] using moveTopValue_run a
          (encodeValues pre ++ encodeV v ++ tail) values restore
      have hr : machineRun (loadProg pre.length)
          (moveTopValueStacks
            (encodeValues pre ++ encodeV v ++ tail) values
            ((encodeV a).reverse ++ restore) [])
          (2 * encodedValuesSize pre + 3 * (encodeV v).length +
            ((encodeV a).reverse ++ restore).length + 2) =
          some (haltCfg (loadProg pre.length)
            (load0Stacks
              (((encodeV a).reverse ++ restore).reverse ++ encodeValues pre ++
                encodeV v ++ tail) (encodeV v ++ values) [] [] [])) := by
        rw [moveTopValueStacks_eq_load0Stacks]
        exact ih ((encodeV a).reverse ++ restore)
      have h := machineRun_seq moveTopValueProg (loadProg pre.length)
        (moveTopValueStacks
          (encodeV a ++ encodeValues pre ++ encodeV v ++ tail) values restore [])
        (moveTopValueStacks
          (encodeValues pre ++ encodeV v ++ tail) values
          ((encodeV a).reverse ++ restore) [])
        (load0Stacks
          (((encodeV a).reverse ++ restore).reverse ++ encodeValues pre ++
            encodeV v ++ tail) (encodeV v ++ values) [] [] []) hm hr
      rw [moveTopValueStacks_eq_load0Stacks] at h
      have ht :
          (encodeV a).length +
              (2 * encodedValuesSize pre + 3 * (encodeV v).length +
                ((encodeV a).reverse ++ restore).length + 2) =
            2 * encodedValuesSize (a :: pre) + 3 * (encodeV v).length +
              restore.length + 2 := by
        simp [encodedValuesSize]
        omega
      rw [ht] at h
      simpa [loadProg, encodeValues, encodedValuesSize, List.reverse_append,
        List.append_assoc] using h

private theorem exec_space_mono {P : Prog dataLayout} {s s' : Stacks dataLayout}
    {t sp sp' : Nat} (h : Exec P s s' t sp) (hsp : sp ≤ sp') :
    Exec P s s' t sp' := by
  exact ⟨h.1, fun u c hu => (h.2 u c hu).trans hsp⟩

private theorem loadProg_exec_restore (pre : List V) (v : V)
    (tail values restore : List VTok) :
    Exec (loadProg pre.length)
      (load0Stacks (encodeValues pre ++ encodeV v ++ tail) values restore [] [])
      (load0Stacks (restore.reverse ++ encodeValues pre ++ encodeV v ++ tail)
        (encodeV v ++ values) [] [] [])
      (2 * encodedValuesSize pre + 3 * (encodeV v).length + restore.length + 2)
      (3 * total dataLayout
        (load0Stacks (encodeValues pre ++ encodeV v ++ tail) values restore [] [])) := by
  induction pre generalizing restore with
  | nil =>
      simpa [loadProg, encodedValuesSize] using
        load0_exec_restore v tail values restore
  | cons a pre ih =>
      let s₀ := load0Stacks
        (encodeV a ++ encodeValues pre ++ encodeV v ++ tail) values restore [] []
      let s₁ := load0Stacks
        (encodeValues pre ++ encodeV v ++ tail) values
        ((encodeV a).reverse ++ restore) [] []
      let s₂ := load0Stacks
        (((encodeV a).reverse ++ restore).reverse ++ encodeValues pre ++
          encodeV v ++ tail) (encodeV v ++ values) [] [] []
      have hm : Exec moveTopValueProg s₀ s₁ (encodeV a).length
          (total dataLayout s₀ + (encodeV a).length) := by
        dsimp [s₀, s₁]
        rw [← moveTopValueStacks_eq_load0Stacks,
          ← moveTopValueStacks_eq_load0Stacks]
        simpa [List.append_assoc] using moveTopValue_exec a
          (encodeValues pre ++ encodeV v ++ tail) values restore
      have hr : Exec (loadProg pre.length) s₁ s₂
          (2 * encodedValuesSize pre + 3 * (encodeV v).length +
            ((encodeV a).reverse ++ restore).length + 2)
          (3 * total dataLayout s₁) := by
        exact ih ((encodeV a).reverse ++ restore)
      have hs := Exec.seq hm hr
      have henvLen :
          (encodeV a ++ encodeValues pre ++ encodeV v ++ tail).length =
            (encodeV a).length +
              (encodeValues pre ++ encodeV v ++ tail).length := by
        simp [List.append_assoc]
      have hrestoreLen : ((encodeV a).reverse ++ restore).length =
          (encodeV a).length + restore.length := by
        simp
      have htotal : total dataLayout s₁ = total dataLayout s₀ := by
        simp only [s₀, s₁, total_load0Stacks]
        omega
      have hlen : (encodeV a).length ≤ total dataLayout s₀ := by
        simp only [s₀, total_load0Stacks]
        omega
      have hspace :
          max (total dataLayout s₀ + (encodeV a).length)
              (3 * total dataLayout s₁) ≤
            3 * total dataLayout s₀ := by
        rw [htotal]
        omega
      have hs' := exec_space_mono hs hspace
      have ht :
          (encodeV a).length +
              (2 * encodedValuesSize pre + 3 * (encodeV v).length +
                ((encodeV a).reverse ++ restore).length + 2) =
            2 * encodedValuesSize (a :: pre) + 3 * (encodeV v).length +
              restore.length + 2 := by
        simp [encodedValuesSize]
        omega
      rw [ht] at hs'
      simpa [s₀, s₂, loadProg, encodeValues, encodedValuesSize,
        List.reverse_append, List.append_assoc] using hs'

theorem loadProg_run (pre : List V) (v : V) (suffix values : List V) :
    machineRun (loadProg pre.length)
      (dataStacks [] [] (pre ++ v :: suffix) values [] [] 0)
      (2 * encodedValuesSize pre + 3 * (encodeV v).length + 2) =
    some (haltCfg (loadProg pre.length)
      (dataStacks [] [] (pre ++ v :: suffix) (v :: values) [] [] 0)) := by
  rw [dataStacks_eq_load0Stacks, dataStacks_eq_load0Stacks]
  simpa [encodeValues_append, List.append_assoc] using
    loadProg_run_restore pre v (encodeValues suffix) (encodeValues values) []

theorem loadProg_exec (pre : List V) (v : V) (suffix values : List V) :
    Exec (loadProg pre.length)
      (dataStacks [] [] (pre ++ v :: suffix) values [] [] 0)
      (dataStacks [] [] (pre ++ v :: suffix) (v :: values) [] [] 0)
      (2 * encodedValuesSize pre + 3 * (encodeV v).length + 2)
      (3 * total dataLayout
        (dataStacks [] [] (pre ++ v :: suffix) values [] [] 0)) := by
  rw [dataStacks_eq_load0Stacks, dataStacks_eq_load0Stacks]
  simpa [encodeValues_append, List.append_assoc] using
    loadProg_exec_restore pre v (encodeValues suffix) (encodeValues values) []

theorem loadProg_run_after_halt (pre : List V) (v : V)
    (suffix values : List V) :
    machineRun (loadProg pre.length)
      (dataStacks [] [] (pre ++ v :: suffix) values [] [] 0)
      (2 * encodedValuesSize pre + 3 * (encodeV v).length + 3) = none := by
  rw [show 2 * encodedValuesSize pre + 3 * (encodeV v).length + 3 =
      (2 * encodedValuesSize pre + 3 * (encodeV v).length + 2) + 1 by omega,
    machineRun_succ, loadProg_run]
  rfl

end RegisterAutomata.PSpace.Lang.Runtime
