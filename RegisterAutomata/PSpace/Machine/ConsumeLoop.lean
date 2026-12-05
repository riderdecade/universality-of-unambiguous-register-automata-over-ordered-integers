import RegisterAutomata.PSpace.Machine.Exec

/-!
# Generic list-consuming loop

Many micro-operations pop tokens from one tape one by one and push them (possibly
transformed) onto other tapes until the source is empty.  `ConsumeSystem`
abstracts such a loop: the configuration is indexed by the remaining list and an
accumulator for everything else.  `run_all` gives the whole run once and for all.
-/

namespace RegisterAutomata.PSpace.Machine

structure ConsumeSystem (Cfg α β : Type) where
  step : Cfg → Option Cfg
  cfgAt : List α → β → Cfg
  push : α → β → β
  doneCfg : β → Cfg
  cons : ∀ (a : α) (l : List α) (acc : β),
    step (cfgAt (a :: l) acc) = some (cfgAt l (push a acc))
  nil : ∀ (acc : β), step (cfgAt [] acc) = some (doneCfg acc)

namespace ConsumeSystem

variable {Cfg α β : Type} (S : ConsumeSystem Cfg α β)

def run (cfg : Cfg) (t : Nat) : Option Cfg :=
  (fun o => o.bind S.step)^[t] (some cfg)

theorem run_one {a b : Cfg} (h : S.step a = some b) : S.run a 1 = some b := by
  simpa [run] using h

theorem run_add {a b c : Cfg} {m n : Nat} (left : S.run a m = some b)
    (right : S.run b n = some c) : S.run a (m + n) = some c := by
  rw [run, Nat.add_comm, Function.iterate_add_apply]
  rw [show (fun o => o.bind S.step)^[m] (some a) = some b by
    simpa [run] using left]
  simpa [run] using right

/-- Consuming a list of `n` tokens and then halting takes `n + 1` steps and
folds the tokens into the accumulator. -/
theorem run_all (l : List α) (acc : β) :
    S.run (S.cfgAt l acc) (l.length + 1) =
      some (S.doneCfg (l.foldl (fun b a => S.push a b) acc)) := by
  induction l generalizing acc with
  | nil => exact S.run_one (S.nil acc)
  | cons a l ih =>
      simp only [List.length_cons, List.foldl_cons]
      rw [show l.length + 1 + 1 = 1 + (l.length + 1) by omega]
      exact S.run_add (S.run_one (S.cons a l acc)) (ih (S.push a acc))

end ConsumeSystem

end RegisterAutomata.PSpace.Machine
