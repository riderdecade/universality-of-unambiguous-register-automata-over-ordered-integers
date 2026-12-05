import RegisterAutomata.PSpace.Machine.Wrappers

namespace RegisterAutomata.PSpace.Lang

inductive V
  | nat (n : ℕ)
  | list (xs : List V)
  deriving Repr

noncomputable instance : DecidableEq V := Classical.decEq V

def V.size : V → ℕ
  | .nat n => n.size + 1
  | .list xs => 2 + (xs.map V.size).sum

def bitsV (x : List Bool) : V :=
  .list (x.map fun b => .nat (if b then 1 else 0))

@[simp] theorem bitsV_nil : bitsV [] = .list [] := rfl

@[simp] theorem bitsV_cons (b : Bool) (x : List Bool) :
    bitsV (b :: x) = .list (.nat (if b then 1 else 0) ::
      (x.map fun c => .nat (if c then 1 else 0))) := rfl

theorem bitValue_injective : Function.Injective (fun b : Bool => V.nat (if b then 1 else 0)) := by
  intro a b h
  cases a <;> cases b <;> simp_all

theorem bitsV_injective : Function.Injective bitsV := by
  intro x y h
  simp only [bitsV, V.list.injEq] at h
  induction x generalizing y with
  | nil =>
      cases y with
      | nil => rfl
      | cons b y => simp at h
  | cons a x ih =>
      cases y with
      | nil => simp at h
      | cons b y =>
          simp only [List.map_cons, List.cons.injEq] at h
          have hab := bitValue_injective h.1
          subst b
          exact congrArg (List.cons a) (ih h.2)

end RegisterAutomata.PSpace.Lang
