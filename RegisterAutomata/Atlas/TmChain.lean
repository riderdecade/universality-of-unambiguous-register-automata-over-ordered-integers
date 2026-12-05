import RegisterAutomata.Atlas.Tm0Spec
import RegisterAutomata.Atlas.TmDecode
import RegisterAutomata.Atlas.TmChainGen
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Computability.PartrecBasis
import Mathlib.Tactic.DeriveFintype

/-!
# T1b: every computable `g : List Bool → Bool` is computed by a finite `TM0` machine

Route: `g` ↦ `G : ℕ → ℕ` (via the binary coding `numOf`) ↦ `ToPartrec.Code` ↦
`PartrecToTM2.tr` (TM2) ↦ `TM2to1.tr` (TM1) ↦ `TM1to0.tr` (TM0).
-/

open Turing

namespace TmChainAux

deriving instance Fintype for PartrecToTM2.K'

/-- The digit of a bit. -/
def bitOf (b : Bool) : PartrecToTM2.Γ' := cond b PartrecToTM2.Γ'.bit1 PartrecToTM2.Γ'.bit0

theorem trNat_bit (k : ℕ) (hk : 1 ≤ k) (b : Bool) :
    PartrecToTM2.trNat (2 * k + cond b 1 0) = bitOf b :: PartrecToTM2.trNat k := by
  obtain ⟨p, hp⟩ : ∃ p : PosNum, (k : Num) = Num.pos p := by
    cases h : (k : Num) with
    | zero => have := congrArg (fun n : Num => (n : ℕ)) h; simp at this; omega
    | pos p => exact ⟨p, rfl⟩
  have hk' : (k : ℕ) = ((p : PosNum) : ℕ) := by
    have := congrArg (fun n : Num => (n : ℕ)) hp; simpa using this
  cases b
  · have : ((2 * k + cond false 1 0 : ℕ) : Num) = Num.pos (PosNum.bit0 p) := by
      apply Num.to_nat_inj.1; simp [hk', two_mul]
    unfold PartrecToTM2.trNat; rw [this, hp]; rfl
  · have : ((2 * k + cond true 1 0 : ℕ) : Num) = Num.pos (PosNum.bit1 p) := by
      apply Num.to_nat_inj.1; simp [hk', two_mul]
    unfold PartrecToTM2.trNat; rw [this, hp]; rfl

theorem trNat_one : PartrecToTM2.trNat 1 = [PartrecToTM2.Γ'.bit1] := rfl

theorem trNat_numOf (x : List Bool) :
    (PartrecToTM2.trNat (numOf x)).reverse = PartrecToTM2.Γ'.bit1 :: x.map bitOf := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x b ih =>
    rw [numOf_append, trNat_bit _ (one_le_numOf x), List.reverse_cons, ih]
    simp

/-- The function computed on codes. -/
def gNat (g : List Bool → Bool) (n : ℕ) : ℕ := cond (g (decNum n)) 1 0

theorem exists_code (g : List Bool → Bool) (hg : Computable g) :
    ∃ c : ToPartrec.Code, ∀ n : ℕ, c.eval [n] = Part.some [gNat g n] := by
  have hG : Computable (gNat g) :=
    Computable.cond (hg.comp primrec_decNum.to_comp) (Computable.const 1) (Computable.const 0)
  have h1 : Nat.Partrec' (fun v : List.Vector ℕ 1 => ((gNat g v.head : ℕ) : Part ℕ)) :=
    Nat.Partrec'.part_iff₁.2 hG
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code h1
  refine ⟨c, fun n => ?_⟩
  have := hc ⟨[n], rfl⟩
  simp at this; exact this

/-- The tape alphabet of the final machine. -/
abbrev Γ1 : Type := TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ')

/-- A non-bottom cell holding `a` on the main stack only. -/
def cellOf (a : PartrecToTM2.Γ') : Γ1 :=
  (false, Function.update (fun _ => none) PartrecToTM2.K'.main (some a))

/-- The two start cells: the stack bottom (`cons`, marked) and the leading `1` bit. -/
def first : List Γ1 :=
  [(true, (cellOf PartrecToTM2.Γ'.cons).2), cellOf PartrecToTM2.Γ'.bit1]

/-- The cell encoding one input bit. -/
def enc (b : Bool) : Γ1 := cellOf (bitOf b)

/-- Reading the answer: does the main stack hold `bit1` in this cell? -/
def ans (γ : Γ1) : Bool := decide (γ.2 PartrecToTM2.K'.main = some PartrecToTM2.Γ'.bit1)

end TmChainAux

open TmChainAux

theorem tm0Computes_of_computable (g : List Bool → Bool) (hg : Computable g) :
    Nonempty (Tm0Computes g) := by
  obtain ⟨c, hc⟩ := exists_code g hg
  letI inst : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩
  -- the TM2 machine computes `gNat g`
  have h2 : ∀ n : ℕ, PartrecToTM2.trList [gNat g n] ∈
      TM2.eval (Γ := fun _ : PartrecToTM2.K' => PartrecToTM2.Γ') (σ := Option PartrecToTM2.Γ')
        PartrecToTM2.tr PartrecToTM2.K'.main (PartrecToTM2.trList [n]) := by
    intro n
    have he := PartrecToTM2.tr_eval c [n]
    rw [hc n] at he
    have hi : (TM2.init PartrecToTM2.K'.main (PartrecToTM2.trList [n]) :
        TM2.Cfg (fun _ : PartrecToTM2.K' => PartrecToTM2.Γ') PartrecToTM2.Λ'
          (Option PartrecToTM2.Γ')) = PartrecToTM2.init c [n] := by
      simp only [TM2.init, PartrecToTM2.init]
      congr 1
      funext k; cases k <;> rfl
    rw [TM2.eval, hi, he]
    exact Part.mem_map (fun c : TM2.Cfg (fun _ : PartrecToTM2.K' => PartrecToTM2.Γ') PartrecToTM2.Λ'
      (Option PartrecToTM2.Γ') => c.stk PartrecToTM2.K'.main)
      (Part.mem_map PartrecToTM2.halt (Part.mem_some [gNat g n]))
  have ss := PartrecToTM2.tr_supports c PartrecToTM2.Cont'.halt
  let M2 : PartrecToTM2.Λ' →
      TM2.Stmt (fun _ : PartrecToTM2.K' => PartrecToTM2.Γ') PartrecToTM2.Λ'
        (Option PartrecToTM2.Γ') := PartrecToTM2.tr
  refine ⟨{ Γ := Γ1
            Λ := TM1to0.Λ' (TM2to1.tr M2)
            fin := inferInstance
            deq := Classical.decEq _
            inh := inferInstance
            inhΛ := inferInstance
            deqΛ := Classical.decEq _
            M := toTM0 M2
            S := TM1to0.trStmts (TM2to1.tr M2)
              (TM2to1.trSupp M2 (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt))
            supports := toTM0_supports M2 ss
            first := first
            enc := enc
            ans := ans
            correct := ?_ }⟩
  intro x
  obtain ⟨L₁, hL₁, L', hb, hm⟩ := toTM0_eval M2 PartrecToTM2.K'.main _ (h2 (numOf x))
  have hinit : TM2to1.trInit (Γ := fun _ : PartrecToTM2.K' => PartrecToTM2.Γ')
      PartrecToTM2.K'.main (PartrecToTM2.trList [numOf x]) = first ++ x.map enc := by
    simp only [TM2to1.trInit, PartrecToTM2.trList, List.reverse_append, trNat_numOf]
    simp [first, enc, cellOf]
  rw [hinit] at hL₁
  refine ⟨L₁, hL₁, ?_⟩
  show decide ((L₁.nth 1).2 PartrecToTM2.K'.main = some PartrecToTM2.Γ'.bit1) = g x
  rw [← hb, TM2to1.addBottom_nth_snd, TM2to1.stk_nth_val 1 hm]
  simp only [gNat, decNum_numOf]
  cases g x <;> rfl
