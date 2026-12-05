import RegisterAutomata.Model.Lemmas

namespace RegisterAutomata

/-- Executable interpretation of the entire guard grammar; no finite-domain
restriction is made on old or guessed new register values. -/
def Guard.check {α : Type} [LT α] [DecidableEq α] [DecidableLT α] {k c : Nat}
    (constants : Fin c → α) (input : α) (old new : Fin k → α) : Guard k c → Bool
  | .truth => true
  | .equal s t => decide (s.eval constants input old new = t.eval constants input old new)
  | .less s t => decide (s.eval constants input old new < t.eval constants input old new)
  | .neg g => !(g.check constants input old new)
  | .conj g h => g.check constants input old new && h.check constants input old new

theorem Guard.check_eq_true_iff {α : Type} [LT α] [DecidableEq α] [DecidableLT α]
    {k c : Nat} (constants : Fin c → α) (input : α) (old new : Fin k → α)
    (g : Guard k c) :
    g.check constants input old new = true ↔ g.eval constants input old new := by
  induction g with
  | truth => simp [Guard.check, Guard.eval]
  | equal s t => simp [Guard.check, Guard.eval]
  | less s t => simp [Guard.check, Guard.eval]
  | neg g ih =>
    change ((! (g.check constants input old new)) = true) ↔ ¬g.eval constants input old new
    cases h : g.check constants input old new <;> simp_all
  | conj g h ihg ihh => simp only [Guard.check, Guard.eval, Bool.and_eq_true, ihg, ihh]

end RegisterAutomata
