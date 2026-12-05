import RegisterAutomata.PSpace.Lang.Syntax

namespace RegisterAutomata.PSpace.Lang

def asNat : V → Option ℕ
  | .nat n => some n
  | _ => none

def asList : V → Option (List V)
  | .list xs => some xs
  | _ => none

noncomputable def evalOp : Op → List V → Option V
  | .add, [.nat a, .nat b] => some (.nat (a + b))
  | .sub, [.nat a, .nat b] => some (.nat (a - b))
  | .mul, [.nat a, .nat b] => some (.nat (a * b))
  | .div, [.nat a, .nat b] => some (.nat (a / b))
  | .mod, [.nat a, .nat b] => some (.nat (a % b))
  | .eq, [a, b] => some (.nat (if a = b then 1 else 0))
  | .lt, [.nat a, .nat b] => some (.nat (if a < b then 1 else 0))
  | .nil, [] => some (.list [])
  | .cons, [a, .list xs] => some (.list (a :: xs))
  | .head, [.list xs] => xs.head?
  | .tail, [.list xs] => some (.list xs.tail)
  | .isNil, [.list xs] => some (.nat (if xs.isEmpty then 1 else 0))
  | .length, [.list xs] => some (.nat xs.length)
  | .nth, [.list xs, .nat i] => xs[i]?
  | .append, [.list xs, .list ys] => some (.list (xs ++ ys))
  | .succ, [.nat n] => some (.nat (n + 1))
  | .pred, [.nat n] => some (.nat (n - 1))
  | .isZero, [.nat n] => some (.nat (if n = 0 then 1 else 0))
  | _, _ => none

theorem evalOp_deterministic {o : Op} {args : List V} {v w : V}
    (hv : evalOp o args = some v) (hw : evalOp o args = some w) : v = w := by
  rw [hv] at hw
  exact Option.some.inj hw

end RegisterAutomata.PSpace.Lang
