import RegisterAutomata.PSpace.Lang.Runtime.ValueEncoding

/-!
# Generic balanced-value scan

Many micro-operations of the VM read one self-delimiting value `encodeV v` token
by token, tracking nesting depth on a unit stack, and push every token onto a
sink tape. This file proves the common induction once, for an abstract step
function. A concrete stage only has to supply the four single-step facts below.
-/

namespace RegisterAutomata.PSpace.Lang.Runtime

/-- An abstract scan: configurations indexed by the remaining source tape, the
sink tape (the scanned tokens, most recent first) and the depth stack. -/
structure ScanSystem (Cfg : Type) (α : Type) (inj : VTok → α) where
  step : Cfg → Option Cfg
  scanCfg : List α → List VTok → List Unit → Cfg
  bit : ∀ (b : Bool) (src : List α) (snk : List VTok) (d : List Unit),
    step (scanCfg (inj (.bit b) :: src) snk d) =
      some (scanCfg src (.bit b :: snk) d)
  opn : ∀ (tok : VTok), (tok = .natOpen ∨ tok = .listOpen) →
    ∀ (src : List α) (snk : List VTok) (d : List Unit),
      step (scanCfg (inj tok :: src) snk d) =
        some (scanCfg src (tok :: snk) (() :: d))
  closeNested : ∀ (src : List α) (snk : List VTok) (d : List Unit),
    step (scanCfg (inj .close :: src) snk (() :: () :: d)) =
      some (scanCfg src (.close :: snk) (() :: d))

namespace ScanSystem

variable {Cfg α : Type} {inj : VTok → α} (S : ScanSystem Cfg α inj)

def runFrom (cfg : Cfg) (t : Nat) : Option Cfg :=
  (fun o => o.bind S.step)^[t] (some cfg)

theorem runFrom_one {a b : Cfg} (h : S.step a = some b) :
    S.runFrom a 1 = some b := by
  simpa [runFrom] using h

theorem runFrom_add {a b c : Cfg} {m n : Nat}
    (left : S.runFrom a m = some b) (right : S.runFrom b n = some c) :
    S.runFrom a (m + n) = some c := by
  rw [runFrom, Nat.add_comm, Function.iterate_add_apply]
  rw [show (fun o => o.bind S.step)^[m] (some a) = some b by
    simpa [runFrom] using left]
  simpa [runFrom] using right

theorem scanBits (bits : List Bool) (tail : List α) (snk : List VTok)
    (d : List Unit) :
    S.runFrom (S.scanCfg (bits.map (fun b => inj (.bit b)) ++ tail) snk d)
        bits.length =
      some (S.scanCfg tail ((bits.map VTok.bit).reverse ++ snk) d) := by
  induction bits generalizing snk with
  | nil => simp [runFrom]
  | cons bit bits ih =>
      simp only [List.map_cons, List.cons_append, List.length_cons]
      rw [show bits.length + 1 = 1 + bits.length by omega]
      apply S.runFrom_add
      · exact S.runFrom_one (S.bit bit _ snk d)
      · simpa [List.reverse_cons, List.append_assoc] using ih (.bit bit :: snk)

mutual
  theorem scanV_nested (value : V) (tail : List α) (snk : List VTok)
      (d : List Unit) :
      S.runFrom (S.scanCfg ((encodeV value).map inj ++ tail) snk (() :: d))
          (encodeV value).length =
        some (S.scanCfg tail ((encodeV value).reverse ++ snk) (() :: d)) := by
    cases value with
    | nat n =>
        have hopen := S.runFrom_one (S.opn .natOpen (Or.inl rfl)
          ((BinaryCodec.writeNat n).map (fun b => inj (.bit b)) ++ inj .close :: tail)
          snk (() :: d))
        have hbits := S.scanBits (BinaryCodec.writeNat n)
          (inj .close :: tail) (.natOpen :: snk) (() :: () :: d)
        have hclose := S.runFrom_one (S.closeNested tail
          ((encodeNatPayload n).reverse ++ .natOpen :: snk) d)
        have run := S.runFrom_add hopen (S.runFrom_add hbits hclose)
        simpa [encodeV, encodeNatPayload, List.map_map, Function.comp_def,
          List.reverse_append, List.append_assoc, Nat.add_comm,
          Nat.add_left_comm, Nat.add_assoc] using run
    | list values =>
        have hopen := S.runFrom_one (S.opn .listOpen (Or.inr rfl)
          ((values.flatMap encodeV).map inj ++ inj .close :: tail) snk (() :: d))
        have hvalues := scanValues_nested values (inj .close :: tail)
          (.listOpen :: snk) (() :: d)
        have hclose := S.runFrom_one (S.closeNested tail
          ((values.flatMap encodeV).reverse ++ .listOpen :: snk) d)
        have run := S.runFrom_add hopen (S.runFrom_add hvalues hclose)
        simpa [encodeV, List.map_append, List.reverse_append,
          List.append_assoc, Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using run

  theorem scanValues_nested (values : List V) (tail : List α)
      (snk : List VTok) (d : List Unit) :
      S.runFrom (S.scanCfg ((values.flatMap encodeV).map inj ++ tail) snk
          (() :: d)) (values.flatMap encodeV).length =
        some (S.scanCfg tail ((values.flatMap encodeV).reverse ++ snk)
          (() :: d)) := by
    cases values with
    | nil => simp [runFrom]
    | cons value values =>
        simp only [List.flatMap_cons, List.length_append, List.map_append]
        apply S.runFrom_add
        · simpa [List.append_assoc] using
            scanV_nested value ((values.flatMap encodeV).map inj ++ tail) snk d
        · simpa [List.reverse_append, List.append_assoc] using
            scanValues_nested values tail ((encodeV value).reverse ++ snk) d
end

/-- Scanning a whole value from the root: starts with an empty depth stack and
ends in `doneCfg` after exactly `|encodeV value|` steps. -/
theorem scanV_root (doneCfg : List α → List VTok → Cfg)
    (closeRoot : ∀ (src : List α) (snk : List VTok),
      S.step (S.scanCfg (inj .close :: src) snk [()]) =
        some (doneCfg src (.close :: snk)))
    (value : V) (tail : List α) (snk : List VTok) :
    S.runFrom (S.scanCfg ((encodeV value).map inj ++ tail) snk [])
        (encodeV value).length =
      some (doneCfg tail ((encodeV value).reverse ++ snk)) := by
  cases value with
  | nat n =>
      have hopen := S.runFrom_one (S.opn .natOpen (Or.inl rfl)
        ((BinaryCodec.writeNat n).map (fun b => inj (.bit b)) ++ inj .close :: tail)
        snk [])
      have hbits := S.scanBits (BinaryCodec.writeNat n)
        (inj .close :: tail) (.natOpen :: snk) [()]
      have hclose := S.runFrom_one (closeRoot tail
        ((encodeNatPayload n).reverse ++ .natOpen :: snk))
      have run := S.runFrom_add hopen (S.runFrom_add hbits hclose)
      simpa [encodeV, encodeNatPayload, List.map_map, Function.comp_def,
        List.reverse_append, List.append_assoc, Nat.add_comm,
        Nat.add_left_comm, Nat.add_assoc] using run
  | list values =>
      have hopen := S.runFrom_one (S.opn .listOpen (Or.inr rfl)
        ((values.flatMap encodeV).map inj ++ inj .close :: tail) snk [])
      have hvalues := scanValues_nested S values (inj .close :: tail)
        (.listOpen :: snk) []
      have hclose := S.runFrom_one (closeRoot tail
        ((values.flatMap encodeV).reverse ++ .listOpen :: snk))
      have run := S.runFrom_add hopen (S.runFrom_add hvalues hclose)
      simpa [encodeV, List.map_append, List.reverse_append,
        List.append_assoc, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using run

end ScanSystem

end RegisterAutomata.PSpace.Lang.Runtime
