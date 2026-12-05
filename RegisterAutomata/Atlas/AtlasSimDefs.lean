import RegisterAutomata.Atlas.AtlasDefs
import RegisterAutomata.Atlas.Tm0Spec
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

open Turing AtlasA

namespace AtlasSim

noncomputable section

def zeroEquiv (α : Type) [Fintype α] (a : α) : α ≃ Fin (Fintype.card α - 1 + 1) :=
  let e : α ≃ Fin (Fintype.card α - 1 + 1) :=
    (Fintype.equivFin α).trans (finCongr (by have := Fintype.card_pos_iff.2 ⟨a⟩; omega))
  e.trans (Equiv.swap (e a) 0)

theorem zeroEquiv_self (α : Type) [Fintype α] (a : α) : zeroEquiv α a a = 0 := by
  simp [zeroEquiv, Equiv.swap_apply_left]

inductive St (k : ℕ) (S : Type) where
  | A | B | C (i : Fin (k+1)) | sim (q : S) | D

def St.equiv (k : ℕ) (S : Type) : St k S ≃ Unit ⊕ Unit ⊕ Fin (k+1) ⊕ S ⊕ Unit where
  toFun
    | .A => .inl () | .B => .inr (.inl ()) | .C i => .inr (.inr (.inl i))
    | .sim q => .inr (.inr (.inr (.inl q))) | .D => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl () => .A | .inr (.inl ()) => .B | .inr (.inr (.inl i)) => .C i
    | .inr (.inr (.inr (.inl q))) => .sim q | .inr (.inr (.inr (.inr ()))) => .D
  left_inv := by intro a; cases a <;> rfl
  right_inv := by intro a; rcases a with _ | _ | _ | _ | _ <;> rfl

instance (k : ℕ) (S : Type) [Fintype S] : Fintype (St k S) :=
  Fintype.ofEquiv _ (St.equiv k S).symm

attribute [local instance] Tm0Computes.fin Tm0Computes.deq Tm0Computes.inh Tm0Computes.inhΛ
  Tm0Computes.deqΛ

variable {g : List Bool → Bool} (T : Tm0Computes g)

abbrev SS := {q // q ∈ T.S}
abbrev Q := St T.first.length (SS T)
abbrev NQ := Fintype.card (Q T) - 1
abbrev NG := Fintype.card T.Γ - 1
def eQ : Q T ≃ Fin (NQ T + 1) := zeroEquiv _ .A
def eG : T.Γ ≃ Fin (NG T + 1) := zeroEquiv _ default

theorem eQ_A : eQ T .A = 0 := zeroEquiv_self _ _
theorem eG_default : eG T default = 0 := zeroEquiv_self _ _

def toQ (q : T.Λ) : Q T := if h : q ∈ T.S then .sim ⟨q, h⟩ else .D

abbrev Op := Operation (Fin (NQ T + 1)) (Fin (NG T + 1)) (Fin 1)

def stp (q : Q T) (idir : Motion) (w : Fin (NG T + 1)) (mv : Motion) : Op T :=
  .step (eQ T q) idir (fun _ => w) (fun _ => mv) none

def dirM : Dir → Motion | .left => .left | .right => .right

def op : Q T → InSym → Fin (NG T + 1) → Op T
  | .A, .right, s => stp T .B .left s .stay
  | .A, _, s => stp T .A .right s .stay
  | .B, .bit b, _ => stp T .B .left (eG T (T.enc b)) .left
  | .B, _, s => stp T (.C (Fin.last _)) .stay s .stay
  | .C i, _, s => if h : (i : ℕ) = 0 then stp T (.sim ⟨default, T.supports.1⟩) .stay s .right
       else stp T (.C ⟨i - 1, by omega⟩) .stay (eG T (T.first.getI (i-1))) .left
  | .sim q, _, s => match T.M q.1 ((eG T).symm s) with
       | none => stp T .D .stay s .right
       | some (q', .write b) => stp T (toQ T q') .stay (eG T b) .stay
       | some (q', .move d) => stp T (toQ T q') .stay s (dirM d)
  | .D, _, s => .halt (T.ans ((eG T).symm s))

def machine : TM := ⟨NQ T, NG T, 1, fun q a r => .one (op T ((eQ T).symm q) a (r 0))⟩

abbrev Cf := Config (machine T)

def nxt (x : List Bool) (c : Cf T) (q' : Q T) (idir : Motion) (w : Fin (NG T + 1)) (mv : Motion) :
    Cf T :=
  { q := eQ T q', p := max 0 (min ((x.length+1 : ℕ) : ℤ) (shift c.p idir)),
    head := fun i => shift (c.head i) mv,
    tape := fun i j => if j = c.head i then w else c.tape i j,
    lo := fun i => min (c.lo i) (shift (c.head i) mv),
    hi := fun i => max (c.hi i) (shift (c.head i) mv),
    trail := c.trail, outRev := c.outRev }

abbrev ex (x : List Bool) (n : ℕ) (c : Cf T) := (machine T).exec x (fun _ => false) n c

theorem exec_succ (x : List Bool) (c : Cf T) {q' idir w mv}
    (h : op T ((eQ T).symm c.q) (symbolAt x c.p) (c.tape (0 : Fin 1) (c.head (0 : Fin 1))) = stp T q' idir w mv)
    (n : ℕ) : ex T x (n+1) c = ex T x n (nxt T x c q' idir w mv) := by
  simp only [ex, TM.exec, machine, h, stp]
  rfl

def Steps (x : List Bool) (c c' : Cf T) (K : ℕ) : Prop := ∀ n, ex T x (n + K) c = ex T x n c'

theorem Steps.refl (x : List Bool) (c : Cf T) : Steps T x c c 0 := fun _ => rfl

theorem Steps.trans {x : List Bool} {c c' c'' : Cf T} {K K' : ℕ} (h : Steps T x c c' K)
    (h' : Steps T x c' c'' K') : Steps T x c c'' (K + K') := by
  intro n
  rw [show n + (K + K') = (n + K') + K by omega, h, h']

theorem Steps.one (x : List Bool) (c : Cf T) {q' idir w mv}
    (h : op T ((eQ T).symm c.q) (symbolAt x c.p) (c.tape (0 : Fin 1) (c.head (0 : Fin 1))) =
      stp T q' idir w mv) : Steps T x c (nxt T x c q' idir w mv) 1 :=
  fun n => exec_succ T x c h n

theorem exec_halt (x : List Bool) (c : Cf T) {b : Bool}
    (h : op T ((eQ T).symm c.q) (symbolAt x c.p) (c.tape (0 : Fin 1) (c.head (0 : Fin 1))) =
      .halt b) : ∃ r, ex T x 1 c = some r ∧ r.yes = b := by
  refine ⟨⟨b, spaceUsed c, c.trail, c.outRev.reverse⟩, ?_, rfl⟩
  simp only [ex, TM.exec, machine, h]

@[simp] theorem nxt_q (x c q' idir w mv) : (nxt T x c q' idir w mv).q = eQ T q' := rfl
@[simp] theorem nxt_p (x c q' idir w mv) : (nxt T x c q' idir w mv).p =
    max 0 (min ((x.length+1 : ℕ) : ℤ) (shift c.p idir)) := rfl
@[simp] theorem nxt_head (x c q' idir w mv) : (nxt T x c q' idir w mv).head (0 : Fin 1) =
    shift (c.head (0 : Fin 1)) mv := rfl
@[simp] theorem nxt_tape (x c q' idir w mv) (j : ℤ) : (nxt T x c q' idir w mv).tape (0 : Fin 1) j =
    if j = c.head (0 : Fin 1) then w else c.tape (0 : Fin 1) j := rfl

end

theorem symbolAt_nonpos (x : List Bool) {p : ℤ} (h : p ≤ 0) : symbolAt x p = .left := by
  simp [symbolAt, h]

theorem symbolAt_right (x : List Bool) : symbolAt x ((x.length : ℤ) + 1) = .right := by
  have h1 : ¬ ((x.length : ℤ) + 1 ≤ 0) := by omega
  have h2 : ((x.length : ℤ) + 1).toNat - 1 = x.length := by omega
  simp [symbolAt, h1]

theorem symbolAt_bit (x : List Bool) (i : ℕ) (hi : i < x.length) :
    symbolAt x ((i : ℤ) + 1) = .bit x[i] := by
  have h1 : ¬ ((i : ℤ) + 1 ≤ 0) := by omega
  have h2 : ((i : ℤ) + 1).toNat - 1 = i := by omega
  simp [symbolAt, h1, hi]

theorem mk₁_nth {Γ : Type} [Inhabited Γ] (l : List Γ) (i : ℤ) :
    (Tape.mk₁ l).nth i = if 0 ≤ i then l.getI i.toNat else default := by
  rcases i with n | n
  · have : (Int.ofNat n) = ((n : ℕ) : ℤ) := rfl
    rw [this, Tape.mk₁, Tape.mk₂, Tape.mk'_nth_nat, ListBlank.nth_mk]
    simp
  · have : ¬ (0 ≤ Int.negSucc n) := by omega
    rw [if_neg this]
    change (ListBlank.mk ([] : List Γ)).nth n = default
    rw [ListBlank.nth_mk, List.getI_nil]

end AtlasSim
