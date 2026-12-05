import RegisterAutomata.Atlas.DcParse
import RegisterAutomata.Statement.Encoding

/-! The decoder and its primitive recursiveness. -/

namespace Dc

open RegisterAutomata RegisterAutomata.WireAutomaton

def resolve (k : ℕ) (rest : List SC) (s : Slot) : ℕ :=
  Sum.elim id (fun c => 1 + k + k +
    min (@List.idxOf SC instBEqOfDecidableEq c ((false, 0) :: rest)) rest.length) s

def resolveI (k : ℕ) (rest : List SC) (i : RI) : PostfixGuard.Instruction :=
  (i.1, resolve k rest i.2.1, resolve k rest i.2.2)

def tblOf (x : List Bool) (a n k m : ℕ) : List (List (List FV)) :=
  (parseMany (fun m => parseMany (fun m => parseMany (pf x k) n m) a m) n m).1

def restOf (T : List (List (List FV))) : List SC :=
  T.flatMap fun row => row.flatMap fun cell => cell.flatMap fun v => v.2

def finish (a n k st : ℕ) (fin : List Bool) (T : List (List (List FV))) : IntegerWire :=
  ((false, 0) :: restOf T, a,
    ((n, k, st), fin, T.map fun row => row.map fun cell => cell.map fun v =>
      v.1.map (resolveI k (restOf T))))

def decode (x : List Bool) : IntegerWire :=
  finish (readNat x).1 (readNat (readNat x).2).1 (readNat (readNat (readNat x).2).2).1
    (readNat (readNat (readNat (readNat x).2).2).2).1
    ((readNat (readNat (readNat (readNat x).2).2).2).2.take (readNat (readNat x).2).1)
    (tblOf x (readNat x).1 (readNat (readNat x).2).1 (readNat (readNat (readNat x).2).2).1
      ((readNat (readNat (readNat (readNat x).2).2).2).2.drop (readNat (readNat x).2).1).length)

/-! Primitive recursiveness. -/

section
open Primrec

variable {α : Type} [Primcodable α]

theorem headD_pr : Primrec fun s : List Bool => s.headD false :=
  (option_getD.comp list_head? (const false)).of_eq fun s => by cases s <;> rfl

theorem readInt_pr : Primrec readInt :=
  (pair (pair headD_pr (fst.comp (readNat_primrec.comp list_tail)))
    (snd.comp (readNat_primrec.comp list_tail))).of_eq fun _ => rfl

theorem readTerm_primrec : Primrec₂ readTerm := by
  have R : Primrec fun p : ℕ × List Bool => readNat p.2 := readNat_primrec.comp snd
  have R2 : Primrec fun p : ℕ × List Bool => readNat (readNat p.2).2 :=
    readNat_primrec.comp (snd.comp R)
  have I : Primrec fun p : ℕ × List Bool => readInt (readNat p.2).2 := readInt_pr.comp (snd.comp R)
  have c : ∀ j : ℕ, Primrec fun p : ℕ × List Bool => (readNat p.2).1 == j := fun j =>
    Primrec.beq.comp (fst.comp R) (const j)
  have h : Primrec fun p : ℕ × List Bool => readTerm p.1 p.2 :=
    (cond (c 0) (pair (sumInl.comp (const 0)) (snd.comp R))
      (cond (c 1) (pair (sumInl.comp (nat_add.comp (const 1) (fst.comp R2))) (snd.comp R2))
        (cond (c 2) (pair (sumInl.comp (nat_add.comp (nat_add.comp (const 1) fst) (fst.comp R2)))
            (snd.comp R2))
          (pair (sumInr.comp (fst.comp I)) (snd.comp I))))).of_eq fun _ => rfl
  exact h

theorem readTerm_pr {k : α → ℕ} {s : α → List Bool} (hk : Primrec k) (hs : Primrec s) :
    Primrec fun a => readTerm (k a) (s a) := readTerm_primrec.comp hk hs

theorem slotConsts_pr : Primrec slotConsts :=
  (sumCasesOn Primrec.id (const ([] : List SC)).to₂
    (list_cons.comp snd (const ([] : List SC))).to₂).of_eq fun s => by cases s <;> rfl

theorem atomOf_pr {fb : α → Bool} {fu fv : α → Slot × List Bool} (hb : Primrec fb)
    (hu : Primrec fu) (hv : Primrec fv) : Primrec fun a => atomOf (fb a) (fu a) (fv a) :=
  (pair (pair (list_cons.comp (pair (cond hb (const 2) (const 1)) (pair (fst.comp hu) (fst.comp hv)))
        (const ([] : List RI)))
      (list_append.comp (slotConsts_pr.comp (fst.comp hu)) (slotConsts_pr.comp (fst.comp hv))))
    (list_length.comp (snd.comp hv))).of_eq fun _ => rfl

theorem parseAtom_pr {k : α → ℕ} {s : α → List Bool} (hk : Primrec k) (hs : Primrec s) :
    Primrec fun a => parseAtom (k a) (s a) :=
  (cond (headD_pr.comp hs)
    (atomOf_pr (headD_pr.comp (list_tail.comp hs)) (readTerm_pr hk (list_drop.comp (const 2) hs))
      (readTerm_pr hk (snd.comp (readTerm_pr hk (list_drop.comp (const 2) hs)))))
    (pair (const (([opI 0], []) : FV)) (list_length.comp (list_tail.comp hs)))).of_eq fun _ => rfl

theorem bothOf_pr {f g : α → FR} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => bothOf (f a) (g a) :=
  (pair (pair (list_append.comp (list_append.comp (fst.comp (fst.comp hf)) (fst.comp (fst.comp hg)))
        (const [opI 4]))
      (list_append.comp (snd.comp (fst.comp hf)) (snd.comp (fst.comp hg))))
    (snd.comp hg)).of_eq fun _ => rfl

theorem negOf_pr {f : α → FR} (hf : Primrec f) : Primrec fun a => negOf (f a) :=
  (pair (pair (list_append.comp (fst.comp (fst.comp hf)) (const [opI 3])) (snd.comp (fst.comp hf)))
    (snd.comp hf)).of_eq fun _ => rfl

theorem fstep_pr {x : α → List Bool} {k : α → ℕ} {l : α → List FR} (hx : Primrec x)
    (hk : Primrec k) (hl : Primrec l) : Primrec fun a => fstep (x a) (k a) (l a) := by
  have S := list_drop.comp (nat_sub.comp (list_length.comp hx) (list_length.comp hl)) hx
  have r1 := (list_getD dflt).comp hl (nat_sub.comp (list_length.comp hl) (const 2))
  exact (cond (headD_pr.comp S) (bothOf_pr r1 ((list_getD dflt).comp hl (snd.comp r1)))
    (cond (headD_pr.comp (list_tail.comp S)) (negOf_pr r1)
      (parseAtom_pr hk (list_drop.comp (const 2) S)))).of_eq fun _ => rfl

theorem pf_primrec : Primrec₂ fun (p : List Bool × ℕ) (m : ℕ) => pf p.1 p.2 m :=
  nat_strong_rec (fun (p : List Bool × ℕ) (m : ℕ) => pf p.1 p.2 m)
    (g := fun p l => some (fstep p.1 p.2 l))
    (option_some.comp (fstep_pr (fst.comp fst) (snd.comp fst) snd))
    (fun p m => by simp only [pf_unfold p.1 p.2 m])

theorem parseMany_pr {β : Type} [Primcodable β] {p : α → ℕ → β × ℕ} (hp : Primrec₂ p)
    {q : α → ℕ} (hq : Primrec q) : Primrec₂ fun a m => parseMany (p a) (q a) m := by
  have P : Primrec fun z : (α × ℕ) × ((List β × ℕ) × ℕ) => p z.1.1 z.2.1.2 :=
    hp.comp (fst.comp fst) (snd.comp (fst.comp snd))
  exact (list_foldl (list_range.comp (hq.comp fst)) (pair (const ([] : List β)) snd)
    (pair (list_concat.comp (fst.comp (fst.comp snd)) (fst.comp P)) (snd.comp P)).to₂).of_eq
    fun _ => rfl

theorem tblOf_primrec : Primrec fun c : List Bool × ℕ × ℕ × ℕ × ℕ =>
    tblOf c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 := by
  have h0 : Primrec₂ fun (c : List Bool × ℕ × ℕ × ℕ × ℕ) (m : ℕ) => pf c.1 c.2.2.2.1 m :=
    pf_primrec.comp (pair (fst.comp fst) (fst.comp (snd.comp (snd.comp (snd.comp fst))))) snd
  have h1 := parseMany_pr h0 (fst.comp (snd.comp snd))
  have h2 := parseMany_pr h1 (fst.comp snd)
  have h3 := parseMany_pr h2 (fst.comp (snd.comp snd))
  exact (fst.comp (h3.comp Primrec.id (snd.comp (snd.comp (snd.comp snd))))).of_eq fun _ => rfl

theorem restOf_pr : Primrec restOf := by
  have c1 : Primrec fun cell : List FV => cell.flatMap fun v => v.2 :=
    list_flatMap Primrec.id (snd.comp snd).to₂
  have c2 : Primrec fun row : List (List FV) => row.flatMap fun cell => cell.flatMap fun v => v.2 :=
    list_flatMap Primrec.id (c1.comp snd).to₂
  exact (list_flatMap Primrec.id (c2.comp snd).to₂).of_eq fun _ => rfl

theorem resolve_pr : Primrec fun z : (ℕ × List SC) × Slot => resolve z.1.1 z.1.2 z.2 :=
  (sumCasesOn snd snd.to₂
    (nat_add.comp (nat_add.comp (nat_add.comp (const 1) (fst.comp (fst.comp fst)))
        (fst.comp (fst.comp fst)))
      (nat_min.comp (list_idxOf.comp snd (list_cons.comp (const ((false, 0) : SC))
          (snd.comp (fst.comp fst))))
        (list_length.comp (snd.comp (fst.comp fst))))).to₂).of_eq
    (by rintro ⟨⟨k, r⟩, s | s⟩ <;> rfl)

theorem finish_primrec : Primrec fun c : (ℕ × ℕ × ℕ × ℕ) × List Bool × List (List (List FV)) =>
    finish c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2 c.2.1 c.2.2 := by
  have R := restOf_pr.comp (snd.comp (snd : Primrec fun c :
    (ℕ × ℕ × ℕ × ℕ) × List Bool × List (List (List FV)) => c.2))
  have K : Primrec fun c : (ℕ × ℕ × ℕ × ℕ) × List Bool × List (List (List FV)) => c.1.2.2.1 :=
    fst.comp (snd.comp (snd.comp fst))
  -- resolving an instruction, with parameter `(k, rest)`
  have RI : Primrec fun z : (ℕ × List SC) × RI => resolveI z.1.1 z.1.2 z.2 :=
    (pair (fst.comp snd) (pair (resolve_pr.comp (pair fst (fst.comp (snd.comp snd))))
      (resolve_pr.comp (pair fst (snd.comp (snd.comp snd)))))).of_eq fun _ => rfl
  have P : Primrec fun z : (ℕ × List SC) × FV => z.2.1.map (resolveI z.1.1 z.1.2) :=
    list_map (fst.comp snd) (RI.comp (pair (fst.comp fst) snd)).to₂
  have C : Primrec fun z : (ℕ × List SC) × List FV => z.2.map fun v => v.1.map (resolveI z.1.1 z.1.2) :=
    list_map snd (P.comp (pair (fst.comp fst) snd)).to₂
  have W : Primrec fun z : (ℕ × List SC) × List (List FV) =>
      z.2.map fun cell => cell.map fun v => v.1.map (resolveI z.1.1 z.1.2) :=
    list_map snd (C.comp (pair (fst.comp fst) snd)).to₂
  have T : Primrec fun z : (ℕ × List SC) × List (List (List FV)) =>
      z.2.map fun row => row.map fun cell => cell.map fun v => v.1.map (resolveI z.1.1 z.1.2) :=
    list_map snd (W.comp (pair (fst.comp fst) snd)).to₂
  exact (pair (list_cons.comp (const ((false, 0) : SC)) R)
    (pair (fst.comp fst) (pair (pair (fst.comp (snd.comp fst)) (pair K (snd.comp (snd.comp (snd.comp fst)))))
      (pair (fst.comp snd) (T.comp (pair (pair K R) (snd.comp snd))))))).of_eq fun _ => rfl

theorem decode_primrec : Primrec decode := by
  have r1 := readNat_primrec
  have r2 := readNat_primrec.comp (snd.comp r1)
  have r3 := readNat_primrec.comp (snd.comp r2)
  have r4 := readNat_primrec.comp (snd.comp r3)
  exact (finish_primrec.comp (pair (pair (fst.comp r1) (pair (fst.comp r2) (pair (fst.comp r3)
      (fst.comp r4))))
    (pair (list_take.comp (fst.comp r2) (snd.comp r4))
      (tblOf_primrec.comp (pair Primrec.id (pair (fst.comp r1) (pair (fst.comp r2) (pair (fst.comp r3)
        (list_length.comp (list_drop.comp (fst.comp r2) (snd.comp r4))))))))))).of_eq fun _ => rfl

end

end Dc
