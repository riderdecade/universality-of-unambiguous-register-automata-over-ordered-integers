import RegisterAutomata.PSpace.Lang.Runtime.DataEncoding

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

inductive Load0Label | scan | restore | emit
  deriving Fintype, DecidableEq

structure Load0Var where
  tok : Option VTok
  nonempty : Bool
  deriving Fintype, DecidableEq, Inhabited

private def Load0Var.isOpen (v : Load0Var) : Bool :=
  match v.tok with | some .natOpen | some .listOpen => true | _ => false

private def Load0Var.isClose (v : Load0Var) : Bool :=
  match v.tok with | some .close => true | _ => false

private def load0Init : Load0Var := ⟨none, false⟩

def load0Prog : Prog dataLayout where
  Label := Load0Label
  Var := Load0Var
  main := .scan
  initial := load0Init
  code
    | .scan =>
        TM2.Stmt.peek DataKey.env (fun v a => ⟨a, v.nonempty⟩)
          (TM2.Stmt.branch (fun v => v.tok.isSome)
            (TM2.Stmt.pop DataKey.env (fun v _ => v)
              (TM2.Stmt.branch Load0Var.isOpen
                (TM2.Stmt.push DataKey.restore (fun v => v.tok.getD .close)
                  (TM2.Stmt.push DataKey.copy (fun v => v.tok.getD .close)
                    (TM2.Stmt.push DataKey.depth (fun _ => ())
                      (TM2.Stmt.load (fun _ => load0Init)
                        (TM2.Stmt.goto fun _ => .scan)))))
                (TM2.Stmt.branch Load0Var.isClose
                  (TM2.Stmt.push DataKey.restore (fun v => v.tok.getD .close)
                    (TM2.Stmt.push DataKey.copy (fun v => v.tok.getD .close)
                      (TM2.Stmt.pop DataKey.depth (fun v _ => v)
                        (TM2.Stmt.peek DataKey.depth
                          (fun v a => ⟨v.tok, a.isSome⟩)
                          (TM2.Stmt.branch (fun v => v.nonempty)
                            (TM2.Stmt.load (fun _ => load0Init)
                              (TM2.Stmt.goto fun _ => .scan))
                            (TM2.Stmt.load (fun _ => load0Init)
                              (TM2.Stmt.goto fun _ => .restore)))))))
                  (TM2.Stmt.push DataKey.restore (fun v => v.tok.getD .close)
                    (TM2.Stmt.push DataKey.copy (fun v => v.tok.getD .close)
                      (TM2.Stmt.load (fun _ => load0Init)
                        (TM2.Stmt.goto fun _ => .scan)))))))
            TM2.Stmt.halt)
    | .restore =>
        TM2.Stmt.peek DataKey.restore (fun v a => ⟨a, v.nonempty⟩)
          (TM2.Stmt.branch (fun v => v.tok.isSome)
            (TM2.Stmt.pop DataKey.restore (fun v _ => v)
              (TM2.Stmt.push DataKey.env (fun v => v.tok.getD .close)
                (TM2.Stmt.load (fun _ => load0Init)
                  (TM2.Stmt.goto fun _ => .restore))))
            (TM2.Stmt.load (fun _ => load0Init)
              (TM2.Stmt.goto fun _ => .emit)))
    | .emit =>
        TM2.Stmt.peek DataKey.copy (fun v a => ⟨a, v.nonempty⟩)
          (TM2.Stmt.branch (fun v => v.tok.isSome)
            (TM2.Stmt.pop DataKey.copy (fun v _ => v)
              (TM2.Stmt.push DataKey.values (fun v => v.tok.getD .close)
                (TM2.Stmt.load (fun _ => load0Init)
                  (TM2.Stmt.goto fun _ => .emit))))
            (TM2.Stmt.load (fun _ => load0Init) TM2.Stmt.halt))

def load0Stacks (env values restore copy : List VTok) (depth : List Unit) :
    Stacks dataLayout
  | .env => env
  | .values => values
  | .restore => restore
  | .copy => copy
  | .depth => depth
  | .input | .output => []

abbrev Load0Cfg := (compile load0Prog).Cfg

def load0Cfg (l : Option Load0Label) (env values restore copy : List VTok)
    (depth : List Unit) : Load0Cfg where
  l := l
  var := load0Init
  stk := load0Stacks env values restore copy depth

private theorem step_scan_open (t : VTok) (ht : t = .natOpen ∨ t = .listOpen)
    (env values restore copy : List VTok) (depth : List Unit) :
    (compile load0Prog).step
      (load0Cfg (some .scan) (t :: env) values restore copy depth) =
    some (load0Cfg (some .scan) env values (t :: restore) (t :: copy) (() :: depth)) := by
  rcases ht with rfl | rfl <;>
    simp [load0Prog, load0Cfg, load0Stacks, load0Init, Load0Var.isOpen,
      Load0Var.isClose, compile, dataLayout, DataKey.Alphabet,
      Turing.TM2.step, Turing.TM2.stepAux] <;>
    congr 3 <;> funext k <;> cases k <;> rfl

private theorem step_scan_bit (b : Bool) (env values restore copy : List VTok)
    (depth : List Unit) :
    (compile load0Prog).step
      (load0Cfg (some .scan) (.bit b :: env) values restore copy depth) =
    some (load0Cfg (some .scan) env values (.bit b :: restore) (.bit b :: copy) depth) := by
  simp [load0Prog, load0Cfg, load0Stacks, load0Init, Load0Var.isOpen,
    Load0Var.isClose, compile, dataLayout, DataKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext k
  cases k <;> rfl

private theorem step_scan_close_nested (env values restore copy : List VTok)
    (depth : List Unit) :
    (compile load0Prog).step
      (load0Cfg (some .scan) (.close :: env) values restore copy (() :: () :: depth)) =
    some (load0Cfg (some .scan) env values (.close :: restore) (.close :: copy)
      (() :: depth)) := by
  simp [load0Prog, load0Cfg, load0Stacks, load0Init, Load0Var.isOpen,
    Load0Var.isClose, compile, dataLayout, DataKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext k
  cases k <;> rfl

private theorem step_scan_close_root (env values restore copy : List VTok) :
    (compile load0Prog).step
      (load0Cfg (some .scan) (.close :: env) values restore copy [()]) =
    some (load0Cfg (some .restore) env values (.close :: restore) (.close :: copy) []) := by
  simp [load0Prog, load0Cfg, load0Stacks, load0Init, Load0Var.isOpen,
    Load0Var.isClose, compile, dataLayout, DataKey.Alphabet,
    Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext k
  cases k <;> rfl

private theorem step_restore_cons (t : VTok) (env values restore copy : List VTok) :
    (compile load0Prog).step
      (load0Cfg (some .restore) env values (t :: restore) copy []) =
    some (load0Cfg (some .restore) (t :: env) values restore copy []) := by
  simp [load0Prog, load0Cfg, load0Stacks, load0Init, compile, dataLayout,
    DataKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext k
  cases k <;> rfl

private theorem step_restore_nil (env values copy : List VTok) :
    (compile load0Prog).step (load0Cfg (some .restore) env values [] copy []) =
    some (load0Cfg (some .emit) env values [] copy []) := by
  simp [load0Prog, load0Cfg, load0Stacks, load0Init, compile, dataLayout,
    DataKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  rfl

private theorem step_emit_cons (t : VTok) (env values copy : List VTok) :
    (compile load0Prog).step (load0Cfg (some .emit) env values [] (t :: copy) []) =
    some (load0Cfg (some .emit) env (t :: values) [] copy []) := by
  simp [load0Prog, load0Cfg, load0Stacks, load0Init, compile, dataLayout,
    DataKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  congr 3
  funext k
  cases k <;> rfl

private theorem step_emit_nil (env values : List VTok) :
    (compile load0Prog).step (load0Cfg (some .emit) env values [] [] []) =
    some (load0Cfg none env values [] [] []) := by
  simp [load0Prog, load0Cfg, load0Stacks, load0Init, compile, dataLayout,
    DataKey.Alphabet, Turing.TM2.step, Turing.TM2.stepAux]
  rfl

def load0RunFrom (c : Load0Cfg) (n : Nat) : Option Load0Cfg :=
  (fun o => o.bind (compile load0Prog).step)^[n] (some c)

private theorem load0RunFrom_one {a b : Load0Cfg}
    (h : (compile load0Prog).step a = some b) : load0RunFrom a 1 = some b := by
  simpa [load0RunFrom] using h

private theorem load0RunFrom_add {a b c : Load0Cfg} {n m : Nat}
    (h₁ : load0RunFrom a n = some b) (h₂ : load0RunFrom b m = some c) :
    load0RunFrom a (n + m) = some c := by
  rw [load0RunFrom, Nat.add_comm, Function.iterate_add_apply]
  rw [show (fun o => o.bind (compile load0Prog).step)^[n] (some a) = some b by
    simpa [load0RunFrom] using h₁]
  simpa [load0RunFrom] using h₂

private theorem scanBits_nested (bs : List Bool) (tail values restore copy : List VTok)
    (depth : List Unit) :
    load0RunFrom
      (load0Cfg (some .scan) (bs.map VTok.bit ++ tail) values restore copy (() :: depth))
      bs.length =
    some (load0Cfg (some .scan) tail values
      ((bs.map VTok.bit).reverse ++ restore)
      ((bs.map VTok.bit).reverse ++ copy) (() :: depth)) := by
  induction bs generalizing restore copy with
  | nil => simp [load0RunFrom, load0Cfg]
  | cons b bs ih =>
      simp only [List.map_cons, List.cons_append, List.length_cons]
      rw [show bs.length + 1 = 1 + bs.length by omega]
      apply load0RunFrom_add
      · exact load0RunFrom_one (step_scan_bit b _ _ _ _ _)
      · simpa [List.reverse_cons, List.append_assoc] using
          ih (.bit b :: restore) (.bit b :: copy)

mutual
  private theorem scanV_nested (v : V) (tail values restore copy : List VTok)
      (depth : List Unit) :
      load0RunFrom
        (load0Cfg (some .scan) (encodeV v ++ tail) values restore copy (() :: depth))
        (encodeV v).length =
      some (load0Cfg (some .scan) tail values ((encodeV v).reverse ++ restore)
        ((encodeV v).reverse ++ copy) (() :: depth)) := by
    cases v with
    | nat n =>
        have ho := load0RunFrom_one (step_scan_open .natOpen (Or.inl rfl)
          (encodeNatPayload n ++ .close :: tail) values restore copy (() :: depth))
        have hb := scanBits_nested (BinaryCodec.writeNat n) (.close :: tail) values
          (.natOpen :: restore) (.natOpen :: copy) (() :: depth)
        have hc := load0RunFrom_one (step_scan_close_nested tail values
          ((encodeNatPayload n).reverse ++ .natOpen :: restore)
          ((encodeNatPayload n).reverse ++ .natOpen :: copy) depth)
        have h := load0RunFrom_add ho (load0RunFrom_add hb hc)
        simpa [encodeV, encodeNatPayload, List.reverse_append, List.append_assoc,
          Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
    | list xs =>
        have ho := load0RunFrom_one (step_scan_open .listOpen (Or.inr rfl)
          (xs.flatMap encodeV ++ .close :: tail) values restore copy (() :: depth))
        have hv := scanValues_nested xs (.close :: tail) values
          (.listOpen :: restore) (.listOpen :: copy) (() :: depth)
        have hc := load0RunFrom_one (step_scan_close_nested tail values
          ((xs.flatMap encodeV).reverse ++ .listOpen :: restore)
          ((xs.flatMap encodeV).reverse ++ .listOpen :: copy) depth)
        have h := load0RunFrom_add ho (load0RunFrom_add hv hc)
        simpa [encodeV, List.reverse_append, List.append_assoc,
          Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

  private theorem scanValues_nested (xs : List V) (tail values restore copy : List VTok)
      (depth : List Unit) :
      load0RunFrom
        (load0Cfg (some .scan) (xs.flatMap encodeV ++ tail) values restore copy (() :: depth))
        (xs.flatMap encodeV).length =
      some (load0Cfg (some .scan) tail values
        ((xs.flatMap encodeV).reverse ++ restore)
        ((xs.flatMap encodeV).reverse ++ copy) (() :: depth)) := by
    cases xs with
    | nil => simp [load0RunFrom, load0Cfg]
    | cons v vs =>
        simp only [List.flatMap_cons, List.length_append]
        apply load0RunFrom_add
        · simpa [List.append_assoc] using
            scanV_nested v (vs.flatMap encodeV ++ tail) values restore copy depth
        · simpa [List.reverse_append, List.append_assoc] using
            scanValues_nested vs tail values ((encodeV v).reverse ++ restore)
              ((encodeV v).reverse ++ copy) depth
end

private theorem scanV_root (v : V) (tail values restore : List VTok) :
    load0RunFrom
      (load0Cfg (some .scan) (encodeV v ++ tail) values restore [] [])
      (encodeV v).length =
    some (load0Cfg (some .restore) tail values ((encodeV v).reverse ++ restore)
      (encodeV v).reverse []) := by
  cases v with
  | nat n =>
      have ho := load0RunFrom_one (step_scan_open .natOpen (Or.inl rfl)
        (encodeNatPayload n ++ .close :: tail) values restore [] [])
      have hb := scanBits_nested (BinaryCodec.writeNat n) (.close :: tail) values
        (.natOpen :: restore) [.natOpen] []
      have hc := load0RunFrom_one (step_scan_close_root tail values
        ((encodeNatPayload n).reverse ++ .natOpen :: restore)
        ((encodeNatPayload n).reverse ++ [.natOpen]))
      have h := load0RunFrom_add ho (load0RunFrom_add hb hc)
      simpa [encodeV, encodeNatPayload, List.reverse_append, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  | list xs =>
      have ho := load0RunFrom_one (step_scan_open .listOpen (Or.inr rfl)
        (xs.flatMap encodeV ++ .close :: tail) values restore [] [])
      have hv := scanValues_nested xs (.close :: tail) values
        (.listOpen :: restore) [.listOpen] []
      have hc := load0RunFrom_one (step_scan_close_root tail values
        ((xs.flatMap encodeV).reverse ++ .listOpen :: restore)
        ((xs.flatMap encodeV).reverse ++ [.listOpen]))
      have h := load0RunFrom_add ho (load0RunFrom_add hv hc)
      simpa [encodeV, List.reverse_append, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

private theorem restore_all (restore env values copy : List VTok) :
    load0RunFrom (load0Cfg (some .restore) env values restore copy []) restore.length =
      some (load0Cfg (some .restore) (restore.reverse ++ env) values [] copy []) := by
  induction restore generalizing env with
  | nil => simp [load0RunFrom, load0Cfg]
  | cons t restore ih =>
      rw [List.length_cons, show restore.length + 1 = 1 + restore.length by omega]
      apply load0RunFrom_add
      · exact load0RunFrom_one (step_restore_cons t env values restore copy)
      · simpa [List.reverse_cons, List.append_assoc] using ih (t :: env)

private theorem emit_all (copy env values : List VTok) :
    load0RunFrom (load0Cfg (some .emit) env values [] copy []) copy.length =
      some (load0Cfg (some .emit) env (copy.reverse ++ values) [] [] []) := by
  induction copy generalizing values with
  | nil => simp [load0RunFrom, load0Cfg]
  | cons t copy ih =>
      rw [List.length_cons, show copy.length + 1 = 1 + copy.length by omega]
      apply load0RunFrom_add
      · exact load0RunFrom_one (step_emit_cons t env values copy)
      · simpa [List.reverse_cons, List.append_assoc] using ih (t :: values)

private theorem dataStacks_load0 (env values : List V) :
    dataStacks [] [] env values [] [] 0 =
      load0Stacks (encodeValues env) (encodeValues values) [] [] [] := by
  funext k
  cases k <;> simp [dataStacks, load0Stacks] <;> rfl

theorem load0_machineRun (v : V) (env values : List V) :
    machineRun load0Prog (dataStacks [] [] (v :: env) values [] [] 0)
      (3 * (encodeV v).length + 2) =
    some (haltCfg load0Prog
      (dataStacks [] [] (v :: env) (v :: values) [] [] 0)) := by
  rw [dataStacks_load0, dataStacks_load0]
  change load0RunFrom
    (load0Cfg (some .scan) (encodeV v ++ encodeValues env) (encodeValues values) [] [] [])
    (3 * (encodeV v).length + 2) = _
  have hs : load0RunFrom
      (load0Cfg (some .scan) (encodeV v ++ encodeValues env) (encodeValues values)
        [] [] [])
      (encodeV v).length =
      some (load0Cfg (some .restore) (encodeValues env) (encodeValues values)
        (encodeV v).reverse (encodeV v).reverse []) := by
    simpa using scanV_root v (encodeValues env) (encodeValues values) []
  have hr := restore_all (encodeV v).reverse (encodeValues env)
    (encodeValues values) (encodeV v).reverse
  have hr' : load0RunFrom
      (load0Cfg (some .restore) (encodeValues env) (encodeValues values)
        (encodeV v).reverse (encodeV v).reverse [])
      (encodeV v).length =
      some (load0Cfg (some .restore) (encodeV v ++ encodeValues env)
        (encodeValues values) [] (encodeV v).reverse []) := by
    simpa using hr
  have hswitch := load0RunFrom_one (step_restore_nil
    (encodeV v ++ encodeValues env) (encodeValues values) (encodeV v).reverse)
  have he := emit_all (encodeV v).reverse (encodeV v ++ encodeValues env)
    (encodeValues values)
  have he' : load0RunFrom
      (load0Cfg (some .emit) (encodeV v ++ encodeValues env) (encodeValues values)
        [] (encodeV v).reverse [])
      (encodeV v).length =
      some (load0Cfg (some .emit) (encodeV v ++ encodeValues env)
        (encodeV v ++ encodeValues values) [] [] []) := by
    simpa using he
  have hhalt := load0RunFrom_one (step_emit_nil (encodeV v ++ encodeValues env)
    (encodeV v ++ encodeValues values))
  have h := load0RunFrom_add hs
    (load0RunFrom_add hr' (load0RunFrom_add hswitch (load0RunFrom_add he' hhalt)))
  have ht : (encodeV v).length + ((encodeV v).length +
      (1 + ((encodeV v).length + 1))) = 3 * (encodeV v).length + 2 := by omega
  rw [← ht]
  change load0RunFrom
    (load0Cfg (some .scan) (encodeV v ++ encodeValues env) (encodeValues values) [] [] [])
    ((encodeV v).length + ((encodeV v).length + (1 + ((encodeV v).length + 1)))) =
    some (load0Cfg none (encodeV v ++ encodeValues env)
      (encodeV v ++ encodeValues values) [] [] [])
  exact h

theorem load0_machineRun_restore (v : V) (tail values restore : List VTok) :
    machineRun load0Prog
      (load0Stacks (encodeV v ++ tail) values restore [] [])
      (3 * (encodeV v).length + restore.length + 2) =
    some (haltCfg load0Prog
      (load0Stacks (restore.reverse ++ encodeV v ++ tail)
        (encodeV v ++ values) [] [] [])) := by
  change load0RunFrom
    (load0Cfg (some .scan) (encodeV v ++ tail) values restore [] [])
    (3 * (encodeV v).length + restore.length + 2) = _
  have hs := scanV_root v tail values restore
  have hr := restore_all ((encodeV v).reverse ++ restore) tail values
    (encodeV v).reverse
  have hswitch := load0RunFrom_one (step_restore_nil
    (((encodeV v).reverse ++ restore).reverse ++ tail) values (encodeV v).reverse)
  have he := emit_all (encodeV v).reverse
    (((encodeV v).reverse ++ restore).reverse ++ tail) values
  have hhalt := load0RunFrom_one (step_emit_nil
    (((encodeV v).reverse ++ restore).reverse ++ tail)
    ((encodeV v).reverse.reverse ++ values))
  have h := load0RunFrom_add hs
    (load0RunFrom_add hr
      (load0RunFrom_add hswitch (load0RunFrom_add he hhalt)))
  have ht : (encodeV v).length + (((encodeV v).reverse ++ restore).length +
      (1 + ((encodeV v).reverse.length + 1))) =
      3 * (encodeV v).length + restore.length + 2 := by
    simp
    omega
  rw [← ht]
  change load0RunFrom
    (load0Cfg (some .scan) (encodeV v ++ tail) values restore [] [])
    ((encodeV v).length + (((encodeV v).reverse ++ restore).length +
      (1 + ((encodeV v).reverse.length + 1)))) =
    some (load0Cfg none (restore.reverse ++ encodeV v ++ tail)
      (encodeV v ++ values) [] [] [])
  simpa [List.reverse_append, List.append_assoc] using h

private def load0LinearWeight (s : Stacks dataLayout) : Nat :=
  (s .input).length + (s .output).length + (s .env).length +
    (s .values).length + (s .restore).length + (s .copy).length +
    (s .depth).length

private def load0Potential' (l : Option Load0Label) (s : Stacks dataLayout) : Nat :=
  match l with
  | some .scan =>
      (s .input).length + (s .output).length + 3 * (s .env).length +
        (s .values).length + (s .restore).length + (s .copy).length +
        (s .depth).length
  | _ => load0LinearWeight s

private def load0Potential (c : Load0Cfg) : Nat :=
  load0Potential' c.l (show Stacks dataLayout from c.stk)

private theorem total_eq_load0LinearWeight (s : Stacks dataLayout) :
    total dataLayout s = load0LinearWeight s := by
  classical
  have huniv : (@Finset.univ DataKey dataLayout.fintypeK : Finset DataKey) =
      {.input, .output, .env, .values, .restore, .copy, .depth} := by
    ext k
    cases k <;> decide
  simp [total, huniv, dataLayout, load0LinearWeight]
  omega

private theorem total_le_load0Potential (c : Load0Cfg) :
    total dataLayout c.stk ≤ load0Potential c := by
  rw [total_eq_load0LinearWeight]
  rcases c with ⟨l, var, s⟩
  change Stacks dataLayout at s
  cases l with
  | none => rfl
  | some l =>
      cases l with
      | scan =>
          simp [load0Potential, load0Potential', load0LinearWeight]
          omega
      | restore | emit => simp [load0Potential, load0Potential', load0LinearWeight]

private theorem load0_step_potential_le {c c' : Load0Cfg}
    (h : (compile load0Prog).step c = some c') :
    load0Potential c' ≤ load0Potential c := by
  rcases c with ⟨l, var, s⟩
  change Stacks dataLayout at s
  cases l with
  | none => simp [Turing.TM2.step] at h
  | some l =>
      cases l with
      | restore =>
          cases hs : s DataKey.restore with
          | nil =>
              simp [load0Prog, compile, dataLayout, DataKey.Alphabet,
                Turing.TM2.step, Turing.TM2.stepAux, hs] at h
              have hc := Option.some.inj h
              subst c'
              simp [load0Potential, load0Potential', load0LinearWeight, dataLayout]
          | cons t ts =>
              simp [load0Prog, compile, dataLayout, DataKey.Alphabet,
                Turing.TM2.step, Turing.TM2.stepAux, hs] at h
              have hc := Option.some.inj h
              subst c'
              simp [load0Potential, load0Potential', load0LinearWeight,
                dataLayout, Function.update, hs]
              omega
      | emit =>
          cases hs : s DataKey.copy with
          | nil =>
              simp [load0Prog, compile, dataLayout, DataKey.Alphabet,
                Turing.TM2.step, Turing.TM2.stepAux, hs] at h
              have hc := Option.some.inj h
              subst c'
              simp [load0Potential, load0Potential', load0LinearWeight, dataLayout]
          | cons t ts =>
              simp [load0Prog, compile, dataLayout, DataKey.Alphabet,
                Turing.TM2.step, Turing.TM2.stepAux, hs] at h
              have hc := Option.some.inj h
              subst c'
              simp [load0Potential, load0Potential', load0LinearWeight,
                dataLayout, Function.update, hs]
              omega
      | scan =>
          cases hs : s DataKey.env with
          | nil =>
              simp [load0Prog, compile, dataLayout, DataKey.Alphabet,
                Turing.TM2.step, Turing.TM2.stepAux, hs] at h
              have hc := Option.some.inj h
              subst c'
              simp [load0Potential, load0Potential', load0LinearWeight,
                dataLayout, hs]
          | cons t ts =>
              cases t with
              | natOpen =>
                  let out : Load0Cfg := {
                    l := some .scan
                    var := load0Init
                    stk := Function.update
                      (Function.update
                        (Function.update
                          (Function.update s DataKey.env ts)
                          DataKey.restore (.natOpen :: s DataKey.restore))
                        DataKey.copy (.natOpen :: s DataKey.copy))
                      DataKey.depth (() :: s DataKey.depth) }
                  have hstep : (compile load0Prog).step
                      { l := some .scan, var := var, stk := s } = some out := by
                    simp [out, load0Prog, compile, dataLayout, DataKey.Alphabet,
                      Load0Var.isOpen, Load0Var.isClose,
                      Turing.TM2.step, Turing.TM2.stepAux, hs]
                    rfl
                  have hc : out = c' := Option.some.inj (hstep.symm.trans h)
                  subst c'
                  simp [load0Potential, load0Potential',
                    out, dataLayout, Function.update, hs, List.length_cons]
                  change (s .input).length + (s .output).length + 3 * ts.length +
                      (s .values).length + ((s .restore).length + 1) +
                      ((s .copy).length + 1) + ((s .depth).length + 1) ≤
                    (s .input).length + (s .output).length + 3 * (ts.length + 1) +
                      (s .values).length + (s .restore).length +
                      (s .copy).length + (s .depth).length
                  omega
              | listOpen =>
                  simp [load0Prog, compile, dataLayout, DataKey.Alphabet,
                    Load0Var.isOpen, Load0Var.isClose,
                    Turing.TM2.step, Turing.TM2.stepAux, hs] at h
                  have hc := Option.some.inj h
                  subst c'
                  simp [load0Potential, load0Potential',
                    dataLayout, Function.update, hs]
                  omega
              | bit b =>
                  simp [load0Prog, compile, dataLayout, DataKey.Alphabet,
                    Load0Var.isOpen, Load0Var.isClose,
                    Turing.TM2.step, Turing.TM2.stepAux, hs] at h
                  have hc := Option.some.inj h
                  subst c'
                  simp [load0Potential, load0Potential',
                    dataLayout, Function.update, hs]
                  omega
              | close =>
                  cases hd : s DataKey.depth with
                  | nil =>
                      simp [load0Prog, compile, dataLayout, DataKey.Alphabet,
                        Load0Var.isOpen, Load0Var.isClose,
                        Turing.TM2.step, Turing.TM2.stepAux, hs, hd] at h
                      have hc := Option.some.inj h
                      subst c'
                      simp [load0Potential, load0Potential', load0LinearWeight,
                        dataLayout, Function.update, hs, hd]
                      omega
                  | cons u us =>
                      cases us with
                      | nil =>
                          simp [load0Prog, compile, dataLayout, DataKey.Alphabet,
                            Load0Var.isOpen, Load0Var.isClose,
                            Turing.TM2.step, Turing.TM2.stepAux, hs, hd] at h
                          have hc := Option.some.inj h
                          subst c'
                          simp [load0Potential, load0Potential', load0LinearWeight,
                            dataLayout, Function.update, hs, hd]
                          omega
                      | cons u' us =>
                          simp [load0Prog, compile, dataLayout, DataKey.Alphabet,
                            Load0Var.isOpen, Load0Var.isClose,
                            Turing.TM2.step, Turing.TM2.stepAux, hs, hd] at h
                          have hc := Option.some.inj h
                          subst c'
                          simp [load0Potential, load0Potential', dataLayout,
                            Function.update, hs, hd]
                          omega

private theorem load0_start_potential_le (v : V) (env values : List V) :
    load0Potential
      (startCfg load0Prog (dataStacks [] [] (v :: env) values [] [] 0)) ≤
    3 * total dataLayout (dataStacks [] [] (v :: env) values [] [] 0) := by
  rw [total_eq_load0LinearWeight]
  simp [startCfg, load0Prog, load0Potential, load0Potential', load0LinearWeight,
    dataLayout, DataKey.Alphabet, dataStacks,
    encodeValues_cons]
  omega

private theorem load0_potential_at (v : V) (env values : List V)
    (u : Nat) (c : Load0Cfg)
    (hrun : machineRun load0Prog (dataStacks [] [] (v :: env) values [] [] 0) u =
      some c) :
    load0Potential c ≤
      3 * total dataLayout (dataStacks [] [] (v :: env) values [] [] 0) := by
  induction u generalizing c with
  | zero =>
      rw [machineRun_zero] at hrun
      have hc := Option.some.inj hrun
      subst c
      exact load0_start_potential_le v env values
  | succ u ih =>
      rw [machineRun_succ] at hrun
      cases hp : machineRun load0Prog
          (dataStacks [] [] (v :: env) values [] [] 0) u with
      | none => simp [hp] at hrun
      | some d =>
          have hstep : (compile load0Prog).step d = some c := by
            simpa [hp] using hrun
          exact (load0_step_potential_le hstep).trans (ih d hp)

theorem load0_exec (v : V) (env values : List V) :
    Exec load0Prog (dataStacks [] [] (v :: env) values [] [] 0)
      (dataStacks [] [] (v :: env) (v :: values) [] [] 0)
      (3 * (encodeV v).length + 2)
      (3 * total dataLayout (dataStacks [] [] (v :: env) values [] [] 0)) := by
  constructor
  · exact load0_machineRun v env values
  · intro u c hrun
    exact (total_le_load0Potential c).trans (load0_potential_at v env values u c hrun)

private theorem load0_start_potential_le_restore
    (env values restore : List VTok) :
    load0Potential
      (startCfg load0Prog (load0Stacks env values restore [] [])) ≤
    3 * total dataLayout (load0Stacks env values restore [] []) := by
  rw [total_eq_load0LinearWeight]
  simp [startCfg, load0Prog, load0Potential, load0Potential', load0LinearWeight,
    load0Stacks, dataLayout, DataKey.Alphabet]
  omega

private theorem load0_potential_at_restore (v : V)
    (tail values restore : List VTok) (u : Nat) (c : Load0Cfg)
    (hrun : machineRun load0Prog
      (load0Stacks (encodeV v ++ tail) values restore [] []) u = some c) :
    load0Potential c ≤ 3 * total dataLayout
      (load0Stacks (encodeV v ++ tail) values restore [] []) := by
  induction u generalizing c with
  | zero =>
      rw [machineRun_zero] at hrun
      have hc := Option.some.inj hrun
      subst c
      exact load0_start_potential_le_restore _ _ _
  | succ u ih =>
      rw [machineRun_succ] at hrun
      cases hp : machineRun load0Prog
          (load0Stacks (encodeV v ++ tail) values restore [] []) u with
      | none => simp [hp] at hrun
      | some d =>
          have hstep : (compile load0Prog).step d = some c := by
            simpa [hp] using hrun
          exact (load0_step_potential_le hstep).trans (ih d hp)

theorem load0_exec_restore (v : V) (tail values restore : List VTok) :
    Exec load0Prog
      (load0Stacks (encodeV v ++ tail) values restore [] [])
      (load0Stacks (restore.reverse ++ encodeV v ++ tail)
        (encodeV v ++ values) [] [] [])
      (3 * (encodeV v).length + restore.length + 2)
      (3 * total dataLayout
        (load0Stacks (encodeV v ++ tail) values restore [] [])) := by
  constructor
  · exact load0_machineRun_restore v tail values restore
  · intro u c hrun
    exact (total_le_load0Potential c).trans
      (load0_potential_at_restore v tail values restore u c hrun)

theorem load0_run_after_halt_restore (v : V) (tail values restore : List VTok) :
    machineRun load0Prog
      (load0Stacks (encodeV v ++ tail) values restore [] [])
      (3 * (encodeV v).length + restore.length + 3) = none := by
  rw [show 3 * (encodeV v).length + restore.length + 3 =
      (3 * (encodeV v).length + restore.length + 2) + 1 by omega,
    machineRun_succ, load0_machineRun_restore]
  rfl

theorem load0_run_after_halt (v : V) (env values : List V) :
    machineRun load0Prog (dataStacks [] [] (v :: env) values [] [] 0)
      (3 * (encodeV v).length + 3) = none := by
  rw [show 3 * (encodeV v).length + 3 =
      (3 * (encodeV v).length + 2) + 1 by omega,
    machineRun_succ, load0_machineRun]
  rfl

end RegisterAutomata.PSpace.Lang.Runtime
