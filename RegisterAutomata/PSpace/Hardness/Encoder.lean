import RegisterAutomata.PSpace.Hardness.EncoderBits
import RegisterAutomata.PSpace.Lang.PolyEmit

/-!
The AL program computing the reduction, and the proof that it produces
`Encoder.outB` in polynomial time.
-/

namespace RegisterAutomata.PSpace.Lang

open RegisterAutomata.PSpace
open RegisterAutomata.PSpace.Lang.Lib

variable {C : Type} {m : Expr EF} {μ : C → ℕ} {D : C → Prop} {env : C → List V}

theorem Poly.pow {f : C → ℕ} (hf : Poly μ D f) (k : ℕ) :
    Poly μ D (fun a => f a ^ k) := by
  induction k with
  | zero => exact (Poly.const 1).mono fun _ _ => by simp
  | succ k ih => exact (ih.mul hf).mono fun _ _ => by rw [pow_succ]

namespace PN

def powX (b : Expr EF) : ℕ → Expr EF
  | 0 => .lit (.nat 1)
  | n + 1 => mulX (powX b n) b

theorem pow {b : Expr EF} {f : C → ℕ} (henv : Poly μ D (fun a => frameSize (env a)))
    (h : PN m μ D env b f) (k : ℕ) :
    PN m μ D env (powX b k) (fun a => f a ^ k) := by
  induction k with
  | zero => exact (PN.lit 1 henv).congr fun _ _ => by simp
  | succ k ih => exact (PN.mul ih h).congr fun _ _ => by rw [pow_succ]

def sumX {α : Type} (l : List α) (e : α → Expr EF) : Expr EF :=
  l.foldr (fun x acc => addX (e x) acc) (.lit (.nat 0))

theorem sum {α : Type} (l : List α) {e : α → Expr EF} {f : α → C → ℕ}
    (henv : Poly μ D (fun a => frameSize (env a)))
    (h : ∀ x ∈ l, PN m μ D env (e x) (f x)) :
    PN m μ D env (sumX l e) (fun a => (l.map fun x => f x a).sum) := by
  induction l with
  | nil => exact PN.lit 0 henv
  | cons x l ih =>
      have := PN.add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))
      exact this

def hornerX (ne : Expr EF) : List ℕ → Expr EF
  | [] => .lit (.nat 0)
  | c :: cs => addX (.lit (.nat c)) (mulX (hornerX ne cs) ne)

theorem hornerE' {ne : Expr EF} {n : C → ℕ}
    (henv : Poly μ D (fun a => frameSize (env a))) (h : PN m μ D env ne n)
    (cs : List ℕ) :
    PN m μ D env (hornerX ne cs) (fun a => horner cs (n a)) := by
  induction cs with
  | nil => exact PN.lit 0 henv
  | cons c cs ih => exact PN.add (PN.lit c henv) (PN.mul ih h)

end PN

namespace Emit

theorem intro_frame {E : Emitter} {f : C → List Bool}
    (h : Poly μ D (fun a => frameSize (env a)) → Emit m μ D env E f) :
    Emit m μ D env E f := fun henv => h henv henv

theorem ifEq {e1 e2 : Expr EF} {x y : C → ℕ} {E1 E2 : Emitter}
    {f g : C → List Bool} (h1 : PN m μ D env e1 x) (h2 : PN m μ D env e2 y)
    (hy : Emit m μ (fun a => D a ∧ x a = y a) env E1 f)
    (hn : Emit m μ (fun a => D a ∧ ¬x a = y a) env E2 g) :
    Emit m μ D env (iteE (PN.eqX e1 e2) E1 E2)
      (fun a => if x a = y a then f a else g a) :=
  Emit.ite (fun a => x a = y a) (PN.eq h1 h2) hy hn

theorem ifLt {e1 e2 : Expr EF} {x y : C → ℕ} {E1 E2 : Emitter}
    {f g : C → List Bool} (h1 : PN m μ D env e1 x) (h2 : PN m μ D env e2 y)
    (hy : Emit m μ (fun a => D a ∧ x a < y a) env E1 f)
    (hn : Emit m μ (fun a => D a ∧ ¬x a < y a) env E2 g) :
    Emit m μ D env (iteE (PN.ltX e1 e2) E1 E2)
      (fun a => if x a < y a then f a else g a) :=
  Emit.ite (fun a => x a < y a) (PN.lt h1 h2) hy hn

end Emit

end RegisterAutomata.PSpace.Lang

namespace RegisterAutomata.PSpace.Hard.Encoder

open Turing
open scoped Classical
open RegisterAutomata.PSpace RegisterAutomata.PSpace.Lang RegisterAutomata.PSpace.Lang.Lib
open RegisterAutomata.PSpace.Lang.Examples
open RegisterAutomata.PSpace.Hard.Automaton RegisterAutomata.PSpace.Hard.Numbering
open RegisterAutomata.PSpace.Lang.PN RegisterAutomata.PSpace.Lang.Emit

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (tm : FinTM2) [∀ k, Fintype (tm.Γ k)]
variable (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool) (p : Polynomial ℕ)
variable {C : Type} {m : Expr EF} {μ : C → ℕ} {D : C → Prop} {env : C → List V}
  {xf : C → List Bool} {s : C → ℕ} {d : ℕ}

/-- The values bound by the main program. -/
def env0 (x : List Bool) : List V :=
  [.nat (Qv tm p x), .nat (Hv tm p x), .nat (Rv tm p x), .nat (Pv p x),
    .nat x.length, bitsV x]

/-- The main bindings are visible `d` entries into the environment. -/
structure Gl (μ : C → ℕ) (D : C → Prop) (env : C → List V)
    (xf : C → List Bool) (d : ℕ) : Prop where
  mu : ∀ a, μ a = (xf a).length
  glob : ∀ a, D a → (env a).drop d = env0 tm p (xf a)

namespace Gl

variable {tm p}

theorem get (G : Gl tm p μ D env xf d) (j : ℕ) (a : C) (ha : D a) :
    (env a)[d + j]? = (env0 tm p (xf a))[j]? := by
  rw [← G.glob a ha, List.getElem?_drop]

theorem restrict (G : Gl tm p μ D env xf d) {D' : C → Prop}
    (h : ∀ a, D' a → D a) : Gl tm p μ D' env xf d :=
  ⟨G.mu, fun a ha => G.glob a (h a ha)⟩

theorem enter (G : Gl tm p μ D env xf d) (N : C → ℕ) (acc : C × ℕ → V) :
    Gl tm p (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < N q.1)
      (fun q => .nat q.2 :: acc q :: env q.1) (fun q => xf q.1) (d + 2) :=
  ⟨fun q => G.mu q.1, fun q hq => G.glob q.1 hq.1⟩

theorem pn (G : Gl tm p μ D env xf d) : Poly μ D (fun a => (xf a).length) :=
  Poly.measure.mono fun a _ => (G.mu a).ge

theorem pP (G : Gl tm p μ D env xf d) : Poly μ D (fun a => Pv p (xf a)) := by
  obtain ⟨cs, hcs⟩ := exists_horner p
  refine ⟨cs.sum, cs.length, fun a _ => ?_⟩
  rw [G.mu a]
  show p.eval (xf a).length ≤ _
  rw [← hcs]
  exact horner_le_bound _ _

theorem pR (G : Gl tm p μ D env xf d) : Poly μ D (fun a => Rv tm p (xf a)) :=
  (Poly.const (K tm)).mul G.pP

theorem pH (G : Gl tm p μ D env xf d) : Poly μ D (fun a => Hv tm p (xf a)) :=
  (G.pP.add (Poly.const 1)).pow (K tm)

theorem pQ (G : Gl tm p μ D env xf d) : Poly μ D (fun a => Qv tm p (xf a)) :=
  (Poly.const 3).add ((Poly.const ((L tm + 1) * S tm)).mul G.pH)

theorem vQ (G : Gl tm p μ D env xf d) (henv : Poly μ D (fun a => frameSize (env a))) :
    PN m μ D env (.var d) (fun a => Qv tm p (xf a)) :=
  PN.var henv G.pQ fun a ha => G.get 0 a ha

theorem vH (G : Gl tm p μ D env xf d) (henv : Poly μ D (fun a => frameSize (env a))) :
    PN m μ D env (.var (d + 1)) (fun a => Hv tm p (xf a)) :=
  PN.var henv G.pH fun a ha => G.get 1 a ha

theorem vR (G : Gl tm p μ D env xf d) (henv : Poly μ D (fun a => frameSize (env a))) :
    PN m μ D env (.var (d + 2)) (fun a => Rv tm p (xf a)) :=
  PN.var henv G.pR fun a ha => G.get 2 a ha

theorem vP (G : Gl tm p μ D env xf d) (henv : Poly μ D (fun a => frameSize (env a))) :
    PN m μ D env (.var (d + 3)) (fun a => Pv p (xf a)) :=
  PN.var henv G.pP fun a ha => G.get 3 a ha

theorem vn (G : Gl tm p μ D env xf d) (henv : Poly μ D (fun a => frameSize (env a))) :
    PN m μ D env (.var (d + 4)) (fun a => (xf a).length) :=
  PN.var henv G.pn fun a ha => G.get 4 a ha

theorem vx (G : Gl tm p μ D env xf d) (henv : Poly μ D (fun a => frameSize (env a))) :
    PB (encProg m) μ D env (.var (d + 5)) (fun a => .list (bitL (xf a))) :=
  PB.var henv fun a ha => G.get 5 a ha

end Gl

/-- Inside the loop over source controls: the control numbered `s` is encoded by
the loop counter, which sits `d - 2` entries into the environment. -/
structure Fr (μ : C → ℕ) (D : C → Prop) (env : C → List V)
    (xf : C → List Bool) (s : C → ℕ) (d : ℕ) : Prop where
  gl : Gl tm p μ D env xf d
  two : 2 ≤ d
  sget : ∀ a, D a → (env a)[d - 2]? = some (.nat (Qv tm p (xf a) - 1 - s a))
  slt : ∀ a, D a → s a < Qv tm p (xf a)

def sE (d : ℕ) : Expr EF := subX (.op .pred [.var d]) (.var (d - 2))
def uE (d : ℕ) : Expr EF := subX (sE d) (.lit (.nat 3))
def hiE (d : ℕ) : Expr EF := modX (uE d) (.var (d + 1))
def wE (d : ℕ) : Expr EF := divX (uE d) (.var (d + 1))
def evE (d : ℕ) : Expr EF := modX (wE d) (.lit (.nat (S tm)))
def elE (d : ℕ) : Expr EF := divX (wE d) (.lit (.nat (S tm)))
def baseE (d : ℕ) : Expr EF := .op .succ [.var (d + 3)]
def digE (d k : ℕ) : Expr EF := modX (divX (hiE d) (powX (baseE d) k)) (baseE d)

namespace Fr

variable {tm p}

theorem restrict (F : Fr tm p μ D env xf s d) {D' : C → Prop}
    (h : ∀ a, D' a → D a) : Fr tm p μ D' env xf s d :=
  ⟨F.gl.restrict h, F.two, fun a ha => F.sget a (h a ha), fun a ha => F.slt a (h a ha)⟩

theorem enter (F : Fr tm p μ D env xf s d) (N : C → ℕ) (acc : C × ℕ → V) :
    Fr tm p (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < N q.1)
      (fun q => .nat q.2 :: acc q :: env q.1) (fun q => xf q.1)
      (fun q => s q.1) (d + 2) := by
  refine ⟨F.gl.enter N acc, by omega, fun q hq => ?_, fun q hq => F.slt q.1 hq.1⟩
  obtain ⟨e, he⟩ : ∃ e, d = e + 2 := ⟨d - 2, by have := F.two; omega⟩
  have h := F.sget q.1 hq.1
  subst he
  simpa using h

theorem vs (F : Fr tm p μ D env xf s d) (henv : Poly μ D (fun a => frameSize (env a))) :
    PN m μ D env (sE d) s := by
  have pi : Poly μ D (fun a => Qv tm p (xf a) - 1 - s a) :=
    F.gl.pQ.mono fun a _ => by omega
  refine (PN.sub (PN.pred (F.gl.vQ henv)) (PN.var henv pi F.sget)).congr
    fun a ha => ?_
  have := F.slt a ha
  omega

theorem vu (F : Fr tm p μ D env xf s d) (henv : Poly μ D (fun a => frameSize (env a))) :
    PN m μ D env (uE d) (fun a => s a - 3) :=
  PN.sub (F.vs henv) (PN.lit 3 henv)

theorem vhi (F : Fr tm p μ D env xf s d) (henv : Poly μ D (fun a => frameSize (env a))) :
    PN m μ D env (hiE d) (fun a => (s a - 3) % Hv tm p (xf a)) :=
  PN.mod (F.vu henv) (F.gl.vH henv) fun _ _ => H_pos tm _

theorem vw (F : Fr tm p μ D env xf s d) (henv : Poly μ D (fun a => frameSize (env a))) :
    PN m μ D env (wE d) (fun a => (s a - 3) / Hv tm p (xf a)) :=
  PN.div (F.vu henv) (F.gl.vH henv) fun _ _ => H_pos tm _

theorem vev (F : Fr tm p μ D env xf s d) (henv : Poly μ D (fun a => frameSize (env a))) :
    PN m μ D env (evE tm d) (fun a => evOf tm p (xf a) (s a)) :=
  PN.mod (F.vw henv) (PN.lit (S tm) henv) fun _ _ => S_pos tm

theorem vel (F : Fr tm p μ D env xf s d) (henv : Poly μ D (fun a => frameSize (env a))) :
    PN m μ D env (elE tm d) (fun a => elOf tm p (xf a) (s a)) :=
  PN.div (F.vw henv) (PN.lit (S tm) henv) fun _ _ => S_pos tm

theorem vbase (F : Fr tm p μ D env xf s d) (henv : Poly μ D (fun a => frameSize (env a))) :
    PN m μ D env (baseE d) (fun a => Pv p (xf a) + 1) :=
  PN.succ (F.gl.vP henv)

theorem vdig (F : Fr tm p μ D env xf s d) (henv : Poly μ D (fun a => frameSize (env a)))
    (k : ℕ) : PN m μ D env (digE d k) (fun a => dig tm p (xf a) (s a) k) :=
  PN.mod (PN.div (F.vhi henv) (PN.pow henv (F.vbase henv) k)
    fun _ _ => Nat.pow_pos (by omega)) (F.vbase henv) fun _ _ => by omega

end Fr

/-! ### Atoms and register loops -/

def atomE (a b : Expr EF) : Emitter :=
  seqE (bitsE [true]) (seqE (natE (.lit (.nat 1))) (seqE (natE a) (natE b)))

theorem emit_atom {a b : Expr EF} {av bv : C → ℕ} (ha : PN m μ D env a av)
    (hb : PN m μ D env b bv) :
    Emit m μ D env (atomE a b) (fun c => atomB (av c) (bv c)) :=
  intro_frame fun henv =>
    Emit.append (Emit.bits [true])
      (Emit.append (Emit.nat (PN.lit 1 henv))
        (Emit.append (Emit.nat ha) (Emit.nat hb)))

def tailE (c : ℕ) : Emitter :=
  seqE (bitsE (insBits [(0, 0, 0)]))
    (loopE c (fun _ => bitsE (insBits [(4, 0, 0)])))

theorem emit_tail (G : Gl tm p μ D env xf d) :
    Emit m μ D env (tailE (d + 2)) (fun a => tailB (Rv tm p (xf a))) :=
  Emit.append (Emit.bits _)
    (Emit.loop (c := d + 2) (N := fun a => Rv tm p (xf a))
      (f := fun _ _ => insBits [(4, 0, 0)]) G.pR (fun a ha => G.get 2 a ha)
      fun _ _ _ _ => Emit.bits _)

def regE (d : ℕ) (body : Fin (K tm) → Expr EF → Emitter) : Emitter :=
  seqE (listE (List.finRange (K tm)) fun k => loopE (d + 3) (body k))
    (tailE (d + 2))

theorem emit_reg (G : Gl tm p μ D env xf d)
    {body : Fin (K tm) → Expr EF → Emitter}
    {f : C → Fin (K tm) → ℕ → List Bool}
    (h : ∀ k : Fin (K tm), ∀ acc : C × ℕ → V,
      Poly (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < Pv p (xf q.1))
        (fun q => V.size (acc q)) →
      ∀ je : Expr EF,
        PN m (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < Pv p (xf q.1))
          (fun q => .nat q.2 :: acc q :: env q.1) je
          (fun q => Pv p (xf q.1) - 1 - q.2) →
        Emit m (fun q : C × ℕ => μ q.1) (fun q => D q.1 ∧ q.2 < Pv p (xf q.1))
          (fun q => .nat q.2 :: acc q :: env q.1) (body k je)
          (fun q => f q.1 k (Pv p (xf q.1) - 1 - q.2))) :
    Emit m μ D env (regE tm d body) (fun a => regB tm p (xf a) (f a)) :=
  Emit.append
    (Emit.list (List.finRange (K tm))
      (f := fun k a => (List.range (Pv p (xf a))).flatMap (f a k))
      fun k _ => Emit.loop (c := d + 3) (N := fun a => Pv p (xf a))
        (f := fun a j => f a k j) G.pP (fun a ha => G.get 3 a ha) (h k))
    (emit_tail tm p G)

def idxE (e k : ℕ) (je : Expr EF) : Expr EF :=
  addX je (mulX (.var (e + 3)) (.lit (.nat k)))

def newE (e : ℕ) (i : Expr EF) : Expr EF :=
  addX (addX (.lit (.nat 1)) (.var (e + 2))) i

def oldE (i : Expr EF) : Expr EF := addX (.lit (.nat 1)) i

def cstE (e : ℕ) (c : Expr EF) : Expr EF :=
  addX (addX (addX (.lit (.nat 1)) (.var (e + 2))) (.var (e + 2))) c

def keepE (e k : ℕ) (je : Expr EF) : Emitter :=
  atomE (newE e (idxE e k je)) (oldE (idxE e k je))

def setE (e k : ℕ) (je c : Expr EF) : Emitter :=
  atomE (newE e (idxE e k je)) (cstE e c)

theorem vidx (G : Gl tm p μ D env xf d) (henv : Poly μ D (fun a => frameSize (env a)))
    (k : Fin (K tm)) {je : Expr EF} {j : C → ℕ} (hj : PN m μ D env je j) :
    PN m μ D env (idxE d k.val je) (fun a => idx tm p (xf a) k (j a)) :=
  PN.add hj (PN.mul (G.vP henv) (PN.lit k.val henv))

theorem vcst (G : Gl tm p μ D env xf d) (henv : Poly μ D (fun a => frameSize (env a)))
    {ce : Expr EF} {c : C → ℕ} (hc : PN m μ D env ce c) :
    PN m μ D env (cstE d ce)
      (fun a => 1 + Rv tm p (xf a) + Rv tm p (xf a) + c a) :=
  PN.add (PN.add (PN.add (PN.lit 1 henv) (G.vR henv)) (G.vR henv)) hc

theorem emit_keep (G : Gl tm p μ D env xf d) (k : Fin (K tm)) {je : Expr EF}
    {j : C → ℕ} (hj : PN m μ D env je j) :
    Emit m μ D env (keepE d k.val je) (fun a => keepB tm p (xf a) k (j a)) :=
  intro_frame fun henv =>
    emit_atom (PN.add (PN.add (PN.lit 1 henv) (G.vR henv)) (vidx tm p G henv k hj))
      (PN.add (PN.lit 1 henv) (vidx tm p G henv k hj))

theorem emit_set (G : Gl tm p μ D env xf d) (k : Fin (K tm)) {je ce : Expr EF}
    {j c : C → ℕ} (hj : PN m μ D env je j) (hc : PN m μ D env ce c) :
    Emit m μ D env (setE d k.val je ce) (fun a => setB tm p (xf a) k (j a) (c a)) :=
  intro_frame fun henv =>
    emit_atom (PN.add (PN.add (PN.lit 1 henv) (G.vR henv)) (vidx tm p G henv k hj))
      (vcst tm p G henv hc)

def keepAllE (d : ℕ) : Emitter := regE tm d fun k je => keepE (d + 2) k.val je

theorem emit_keepAll (G : Gl tm p μ D env xf d) :
    Emit m μ D env (keepAllE tm d) (fun a => keepAllB tm p (xf a)) :=
  emit_reg tm p G (f := fun a => keepB tm p (xf a)) fun k acc _ _ hj =>
    emit_keep tm p (G.enter (fun a => Pv p (xf a)) acc) k hj

/-! ### The start guard -/

def startBodyE (e : ℕ) (k : Fin (K tm)) (je : Expr EF) : Emitter :=
  if k = kEquiv tm tm.k₀ then
    iteE (ltX je (.var (e + 4)))
      (iteE (bitAtX (subX (subX (.var (e + 4)) (.lit (.nat 1))) je) (.var (e + 5)))
        (setE e k.val je (.lit (.nat (inCode tm eIn true))))
        (setE e k.val je (.lit (.nat (inCode tm eIn false)))))
      (setE e k.val je (.lit (.nat 0)))
  else setE e k.val je (.lit (.nat 0))

theorem emit_startBody (G : Gl tm p μ D env xf d) (k : Fin (K tm)) {je : Expr EF}
    {j : C → ℕ} (hj : PN m μ D env je j) :
    Emit m μ D env (startBodyE tm eIn d k je)
      (fun a => startB tm eIn p (xf a) k (j a)) := by
  refine intro_frame fun henv => ?_
  unfold startBodyE startB
  by_cases hk : k = kEquiv tm tm.k₀
  · simp only [if_pos hk]
    refine Emit.ifLt hj (G.vn henv) ?_
      (emit_set tm p (G.restrict fun _ h => h.1) k (hj.restrict fun _ h => h.1)
        (PN.lit 0 (henv.restrict fun _ h => h.1)))
    set D1 : C → Prop := fun a => D a ∧ j a < (xf a).length with hD1
    have G1 : Gl tm p μ D1 env xf d := G.restrict fun _ h => h.1
    have henv1 : Poly μ D1 (fun a => frameSize (env a)) :=
      henv.restrict fun _ h => h.1
    have hj1 : PN m μ D1 env je j := hj.restrict fun _ h => h.1
    have hpos : PN m μ D1 env
        (subX (subX (.var (d + 4)) (.lit (.nat 1))) je)
        (fun a => (xf a).length - 1 - j a) :=
      PN.sub (PN.sub (G1.vn henv1) (PN.lit 1 henv1)) hj1
    have hbit := PN.bitAt (m := m) hpos (xe := .var (d + 5)) trivial (G1.vx henv1)
      (fun a => (xf a).getD ((xf a).length - 1 - j a) false) (fun a ha => by
        have : (xf a).length - 1 - j a < (xf a).length := by
          have := ha.2
          omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this])
    refine Emit.ite
      (fun a => (xf a).getD ((xf a).length - 1 - j a) false = true) hbit ?_ ?_
    · exact emit_set tm p (G1.restrict fun _ h => h.1) k
        (hj1.restrict fun _ h => h.1)
        (PN.lit _ (henv1.restrict fun _ h => h.1))
    · exact emit_set tm p (G1.restrict fun _ h => h.1) k
        (hj1.restrict fun _ h => h.1)
        (PN.lit _ (henv1.restrict fun _ h => h.1))
  · simp only [if_neg hk]
    exact emit_set tm p G k hj (PN.lit 0 henv)

/-! ### Simulation guards -/

def survE (e : ℕ) (ef : Window.Effect tm.Γ) (k : Fin (K tm)) : Expr EF :=
  subX (digE e k.val) (.lit (.nat (ef.pops (stack tm k))))

def updBodyE (e : ℕ) (ef : Window.Effect tm.Γ) (k : Fin (K tm)) (je : Expr EF) :
    Emitter :=
  iteE (ltX je (survE tm e ef k)) (keepE e k.val je)
    (iteE (ltX (subX je (survE tm e ef k))
        (.lit (.nat (ef.pushed (stack tm k)).length)))
      (listE (List.finRange (ef.pushed (stack tm k)).length)
        fun i : Fin (ef.pushed (stack tm k)).length =>
        iteE (eqX (subX je (survE tm e ef k)) (.lit (.nat i.val)))
          (setE e k.val je (.lit (.nat (pushCode tm ef k i.rev))))
          (fun ae => ae))
      (keepE e k.val je))

theorem emit_updBody (F : Fr tm p μ D env xf s d) (ef : Window.Effect tm.Γ)
    (k : Fin (K tm)) {je : Expr EF} {j : C → ℕ} (hj : PN m μ D env je j) :
    Emit m μ D env (updBodyE tm d ef k je)
      (fun a => updB tm p (xf a) (s a) ef k (j a)) := by
  refine intro_frame fun henv => ?_
  have hs : PN m μ D env (survE tm d ef k)
      (fun a => dig tm p (xf a) (s a) k.val - ef.pops (stack tm k)) :=
    PN.sub (F.vdig henv k.val) (PN.lit _ henv)
  refine Emit.ifLt hj hs
    (emit_keep tm p (F.gl.restrict fun _ h => h.1) k (hj.restrict fun _ h => h.1))
    ?_
  refine Emit.ifLt ((PN.sub hj hs).restrict fun _ h => h.1)
    (PN.lit _ (henv.restrict fun _ h => h.1)) ?_
    (emit_keep tm p (F.gl.restrict fun _ h => h.1.1) k
      (hj.restrict fun _ h => h.1.1))
  refine Emit.list _
    (f := fun (i : Fin (ef.pushed (stack tm k)).length) a =>
      if j a - (dig tm p (xf a) (s a) k.val - ef.pops (stack tm k)) = i.val then
        setB tm p (xf a) k (j a) (pushCode tm ef k i.rev) else [])
    fun i _ => ?_
  refine Emit.ifEq ((PN.sub hj hs).restrict fun _ h => h.1.1)
    (PN.lit _ (henv.restrict fun _ h => h.1.1)) ?_ Emit.nil
  exact emit_set tm p (F.gl.restrict fun _ h => h.1.1.1) k
    (hj.restrict fun _ h => h.1.1.1) (PN.lit _ (henv.restrict fun _ h => h.1.1.1))

def rowE (d : ℕ) (st : Stacks tm) (k : Fin (K tm)) : Emitter :=
  seqE (listE (List.finRange (st (stack tm k)).length)
    fun r : Fin (st (stack tm k)).length =>
      atomE (addX (.lit (.nat 1))
          (addX (subX (subX (digE d k.val) (.lit (.nat 1))) (.lit (.nat r.val)))
            (mulX (.var (d + 3)) (.lit (.nat k.val)))))
        (cstE d (.lit (.nat
          (symbolCode tm (stack tm k) ((st (stack tm k)).get r)).val))))
    (bitsE (tailB (st (stack tm k)).length))

theorem emit_row (F : Fr tm p μ D env xf s d) (st : Stacks tm) (k : Fin (K tm)) :
    Emit m μ D env (rowE tm d st k)
      (fun a => winRowB tm p (xf a) (s a) st k) := by
  refine intro_frame fun henv => ?_
  refine Emit.append (Emit.list _
    (f := fun r a => atomB (1 + (dig tm p (xf a) (s a) k.val - 1 - r.val +
        Pv p (xf a) * k.val))
      (1 + Rv tm p (xf a) + Rv tm p (xf a) +
        (symbolCode tm (stack tm k) ((st (stack tm k)).get r)).val))
    fun r _ => ?_) (Emit.bits _)
  exact emit_atom
    (PN.add (PN.lit 1 henv)
      (PN.add (PN.sub (PN.sub (F.vdig henv k.val) (PN.lit 1 henv))
          (PN.lit r.val henv))
        (PN.mul (F.gl.vP henv) (PN.lit k.val henv))))
    (vcst tm p F.gl henv (PN.lit _ henv))

def winE (d : ℕ) (st : Stacks tm) : Emitter :=
  seqE (listE (List.finRange (K tm)) (rowE tm d st)) (bitsE (tailB (K tm)))

theorem emit_win (F : Fr tm p μ D env xf s d) (st : Stacks tm) :
    Emit m μ D env (winE tm d st) (fun a => winB tm p (xf a) (s a) st) :=
  Emit.append (Emit.list _
    (f := fun k a => winRowB tm p (xf a) (s a) st k)
    fun k _ => emit_row tm p F st k) (Emit.bits _)

def nhE (d : ℕ) (ef : Window.Effect tm.Γ) (k : Fin (K tm)) : Expr EF :=
  addX (survE tm d ef k) (.lit (.nat (ef.pushed (stack tm k)).length))

theorem vnh (F : Fr tm p μ D env xf s d)
    (henv : Poly μ D (fun a => frameSize (env a))) (ef : Window.Effect tm.Γ)
    (k : Fin (K tm)) :
    PN m μ D env (nhE tm d ef k) (fun a => newH tm p (xf a) (s a) ef k) :=
  PN.add (PN.sub (F.vdig henv k.val) (PN.lit _ henv)) (PN.lit _ henv)

def badE (d : ℕ) (ef : Window.Effect tm.Γ) : Expr EF :=
  sumX (List.finRange (K tm)) fun k => subX (nhE tm d ef k) (.var (d + 3))

theorem vbad (F : Fr tm p μ D env xf s d)
    (henv : Poly μ D (fun a => frameSize (env a))) (ef : Window.Effect tm.Γ) :
    PN m μ D env (badE tm d ef) (fun a => bad tm p (xf a) (s a) ef) :=
  PN.sum _ (f := fun k a => newH tm p (xf a) (s a) ef k - Pv p (xf a)) henv
    fun k _ => PN.sub (vnh tm p F henv ef k) (F.gl.vP henv)

def targetE (d : ℕ) (sm : Window.Summary tm.Γ tm.Λ tm.σ) : Expr EF :=
  addX (.lit (.nat 3))
    (addX (sumX (List.finRange (K tm)) fun k =>
        mulX (nhE tm d sm.effect k) (powX (baseE d) k.val))
      (mulX (.var (d + 1))
        (.lit (.nat ((varEquiv tm sm.var).val + S tm * labelIndex tm sm.label)))))

theorem vtarget (F : Fr tm p μ D env xf s d)
    (henv : Poly μ D (fun a => frameSize (env a)))
    (sm : Window.Summary tm.Γ tm.Λ tm.σ) :
    PN m μ D env (targetE tm d sm)
      (fun a => targetCode tm p (xf a) (s a) sm) :=
  PN.add (PN.lit 3 henv)
    (PN.add
      (PN.sum _ (f := fun k a =>
          newH tm p (xf a) (s a) sm.effect k * (Pv p (xf a) + 1) ^ k.val) henv
        fun k _ => PN.mul (vnh tm p F henv sm.effect k)
          (PN.pow henv (F.vbase henv) k.val))
      (PN.mul (F.gl.vH henv) (PN.lit _ henv)))

def caseE (d : ℕ) (te : Expr EF) (l : tm.Λ) (v : tm.σ) (st : Stacks tm) : Emitter :=
  iteE (eqX (badE tm d (Window.summarize (tm.m l) v st).effect) (.lit (.nat 0)))
    (iteE (eqX te (targetE tm d (Window.summarize (tm.m l) v st)))
      (seqE (winE tm d st)
        (seqE (regE tm d fun k je =>
            updBodyE tm (d + 2) (Window.summarize (tm.m l) v st).effect k je)
          (bitsE (insBits [(4, 0, 0)]))))
      (bitsE falseB))
    (iteE (eqX te (.lit (.nat 2)))
      (seqE (winE tm d st) (seqE (keepAllE tm d) (bitsE (insBits [(4, 0, 0)]))))
      (bitsE falseB))

variable {t : C → ℕ} {te : Expr EF}

theorem emit_case (F : Fr tm p μ D env xf s d) (ht : PN m μ D env te t)
    (l : tm.Λ) (v : tm.σ) (st : Stacks tm) :
    Emit m μ D env (caseE tm d te l v st)
      (fun a => caseB tm p (xf a) (s a) (t a) l v st) := by
  refine intro_frame fun henv => ?_
  refine Emit.ifEq (vbad tm p F henv _) (PN.lit 0 henv) ?_ ?_
  · set D1 : C → Prop := fun a => D a ∧
      bad tm p (xf a) (s a) (Window.summarize (tm.m l) v st).effect = 0
    have F1 : Fr tm p μ D1 env xf s d := F.restrict fun _ h => h.1
    have henv1 : Poly μ D1 (fun a => frameSize (env a)) :=
      henv.restrict fun _ h => h.1
    refine Emit.ifEq (ht.restrict fun _ h => h.1) (vtarget tm p F1 henv1 _) ?_
      (Emit.bits _)
    have F2 := F1.restrict (D' := fun a => D1 a ∧
      t a = targetCode tm p (xf a) (s a) (Window.summarize (tm.m l) v st))
      fun _ h => h.1
    refine (Emit.append (emit_win tm p F2 st) (Emit.append
      (emit_reg tm p F2.gl
        (f := fun a => updB tm p (xf a) (s a) (Window.summarize (tm.m l) v st).effect)
        fun k acc _ _ hj =>
          emit_updBody tm p (F2.enter (fun a => Pv p (xf a)) acc) _ k hj)
      (Emit.bits _))).congr fun a _ => by rw [List.append_assoc]
  · have F1 := F.restrict (D' := fun a => D a ∧
      ¬bad tm p (xf a) (s a) (Window.summarize (tm.m l) v st).effect = 0)
      fun _ h => h.1
    refine Emit.ifEq (ht.restrict fun _ h => h.1)
      (PN.lit 2 (henv.restrict fun _ h => h.1)) ?_ (Emit.bits _)
    have F2 := F1.restrict (D' := fun a => (D a ∧
      ¬bad tm p (xf a) (s a) (Window.summarize (tm.m l) v st).effect = 0) ∧ t a = 2)
      fun _ h => h.1
    refine (Emit.append (emit_win tm p F2 st)
      (Emit.append (emit_keepAll tm p F2.gl) (Emit.bits _))).congr
        fun a _ => by rw [List.append_assoc]

def simE (d : ℕ) (te : Expr EF) (l : tm.Λ) (v : tm.σ) {n : ℕ}
    (w : Fin (K tm) → Fin (n + 1)) : Emitter :=
  seqE (listE (stacksOf tm w) fun st =>
      seqE (caseE tm d te l v st) (bitsE (insBits [(3, 0, 0)])))
    (seqE (bitsE (insBits [(0, 0, 0)]))
      (seqE (listE (stacksOf tm w) fun _ => bitsE (insBits [(4, 0, 0)]))
        (bitsE (insBits [(3, 0, 0)]))))

theorem emit_sim (F : Fr tm p μ D env xf s d) (ht : PN m μ D env te t)
    (l : tm.Λ) (v : tm.σ) {n : ℕ} (w : Fin (K tm) → Fin (n + 1)) :
    Emit m μ D env (simE tm d te l v w)
      (fun a => simB tm p (xf a) (s a) (t a) l v w) := by
  have h1 : Emit m μ D env
      (listE (stacksOf tm w) fun st =>
        seqE (caseE tm d te l v st) (bitsE (insBits [(3, 0, 0)])))
      (fun a => (stacksOf tm w).flatMap fun st =>
        caseB tm p (xf a) (s a) (t a) l v st ++ insBits [(3, 0, 0)]) :=
    Emit.list _ (f := fun st a =>
        caseB tm p (xf a) (s a) (t a) l v st ++ insBits [(3, 0, 0)])
      fun st _ => Emit.append (emit_case tm p F ht l v st) (Emit.bits _)
  have h2 : Emit m μ D env
      (listE (stacksOf tm w) (fun _ => bitsE (insBits [(4, 0, 0)])))
      (fun _ => (stacksOf tm w).flatMap fun _ => insBits [(4, 0, 0)]) :=
    Emit.list _ (f := fun _ _ => insBits [(4, 0, 0)]) fun _ _ => Emit.bits _
  refine (Emit.append h1 (Emit.append (Emit.bits (insBits [(0, 0, 0)]))
    (Emit.append h2 (Emit.bits (insBits [(3, 0, 0)]))))).congr fun a _ => ?_
  simp only [simB, List.append_assoc]

def minE (d n : ℕ) : Expr EF :=
  sumX (List.finRange (K tm)) fun k =>
    mulX (subX (digE d k.val) (subX (digE d k.val) (.lit (.nat n))))
      (powX (.lit (.nat (n + 1))) k.val)

theorem vmin (F : Fr tm p μ D env xf s d)
    (henv : Poly μ D (fun a => frameSize (env a))) (n : ℕ) :
    PN m μ D env (minE tm d n) (fun a => minCode tm p (xf a) (s a) n) := by
  refine PN.sum _ (f := fun (k : Fin (K tm)) a =>
    min n (dig tm p (xf a) (s a) k.val) * (n + 1) ^ k.val) henv fun k _ => ?_
  refine PN.mul ((PN.sub (F.vdig henv k.val)
    (PN.sub (F.vdig henv k.val) (PN.lit n henv))).congr fun a _ => by omega)
    (PN.pow henv (PN.lit (n + 1) henv) k.val)

def simAllE (d : ℕ) (te : Expr EF) (l : tm.Λ) (v : tm.σ) : Emitter :=
  listE (Finset.univ : Finset (Fin (K tm) → Fin (Window.depth (tm.m l) + 1))).toList
    fun w => iteE (eqX (minE tm d (Window.depth (tm.m l)))
        (.lit (.nat (finFunctionFinEquiv w).val)))
      (simE tm d te l v w) (fun ae => ae)

theorem emit_simAll (F : Fr tm p μ D env xf s d) (ht : PN m μ D env te t)
    (l : tm.Λ) (v : tm.σ) :
    Emit m μ D env (simAllE tm d te l v)
      (fun a => simAllB tm p (xf a) (s a) (t a) l v) := by
  refine intro_frame fun henv => ?_
  refine Emit.list _ (f := fun w a =>
    if minCode tm p (xf a) (s a) (Window.depth (tm.m l)) = (finFunctionFinEquiv w).val
    then simB tm p (xf a) (s a) (t a) l v w else []) fun w _ => ?_
  refine Emit.ifEq (vmin tm p F henv _) (PN.lit _ henv) ?_ Emit.nil
  exact emit_sim tm p (F.restrict fun _ h => h.1) (ht.restrict fun _ h => h.1) l v w

/-! ### Halting, starting, and the whole transition guard -/

def haltCondE (d : ℕ) : Emitter :=
  iteE (eqX (digE d (kEquiv tm tm.k₁).val) (.lit (.nat 1)))
    (atomE (addX (.lit (.nat 1))
        (addX (.lit (.nat 0))
          (mulX (.var (d + 3)) (.lit (.nat (kEquiv tm tm.k₁).val)))))
      (cstE d (.lit (.nat (outTrue tm eOut)))))
    (bitsE falseB)

theorem emit_haltCond (F : Fr tm p μ D env xf s d) :
    Emit m μ D env (haltCondE tm eOut d)
      (fun a => haltCondB tm eOut p (xf a) (s a)) := by
  refine intro_frame fun henv => ?_
  refine Emit.ifEq (F.vdig henv _) (PN.lit 1 henv) ?_ (Emit.bits _)
  have F1 := F.restrict (D' := fun a => D a ∧
    dig tm p (xf a) (s a) (kEquiv tm tm.k₁).val = 1) fun _ h => h.1
  have henv1 : Poly μ (fun a => D a ∧
      dig tm p (xf a) (s a) (kEquiv tm tm.k₁).val = 1)
      (fun a => frameSize (env a)) := henv.restrict fun _ h => h.1
  exact emit_atom
    (PN.add (PN.lit 1 henv1)
      (PN.add (PN.lit 0 henv1) (PN.mul (F1.gl.vP henv1) (PN.lit _ henv1))))
    (vcst tm p F1.gl henv1 (PN.lit _ henv1))

def haltedE (d : ℕ) (te : Expr EF) : Emitter :=
  iteE (eqX te (.lit (.nat 1)))
    (seqE (haltCondE tm eOut d)
      (seqE (keepAllE tm d) (bitsE (insBits [(4, 0, 0)]))))
    (iteE (eqX te (.lit (.nat 2)))
      (seqE (haltCondE tm eOut d) (seqE (bitsE (insBits [(3, 0, 0)]))
        (seqE (keepAllE tm d) (bitsE (insBits [(4, 0, 0)])))))
      (bitsE falseB))

theorem emit_halted (F : Fr tm p μ D env xf s d) (ht : PN m μ D env te t) :
    Emit m μ D env (haltedE tm eOut d te)
      (fun a => haltedB tm eOut p (xf a) (s a) (t a)) := by
  refine intro_frame fun henv => ?_
  refine Emit.ifEq ht (PN.lit 1 henv) ?_ ?_
  · have F1 := F.restrict (D' := fun a => D a ∧ t a = 1) fun _ h => h.1
    refine (Emit.append (emit_haltCond tm eOut p F1)
      (Emit.append (emit_keepAll tm p F1.gl) (Emit.bits _))).congr
        fun a _ => by rw [List.append_assoc]
  · refine Emit.ifEq (ht.restrict fun _ h => h.1)
      (PN.lit 2 (henv.restrict fun _ h => h.1)) ?_ (Emit.bits _)
    have F1 := F.restrict (D' := fun a => (D a ∧ ¬t a = 1) ∧ t a = 2)
      fun _ h => h.1.1
    refine (Emit.append (emit_haltCond tm eOut p F1)
      (Emit.append (Emit.bits (insBits [(3, 0, 0)]))
        (Emit.append (emit_keepAll tm p F1.gl) (Emit.bits _)))).congr
          fun a _ => by simp only [List.append_assoc]

def startTargetE (d : ℕ) : Expr EF :=
  addX (.lit (.nat 3))
    (addX (sumX (List.finRange (K tm)) fun k =>
        mulX (if k = kEquiv tm tm.k₀ then .var (d + 4) else .lit (.nat 0))
          (powX (baseE d) k.val))
      (mulX (.var (d + 1))
        (.lit (.nat ((varEquiv tm tm.initialState).val +
          S tm * labelIndex tm (some tm.main))))))

theorem vstartTarget (F : Fr tm p μ D env xf s d)
    (henv : Poly μ D (fun a => frameSize (env a))) :
    PN m μ D env (startTargetE tm d) (fun a => startTarget tm p (xf a)) := by
  refine PN.add (PN.lit 3 henv)
    (PN.add
      (PN.sum _ (f := fun k a =>
          (if k = kEquiv tm tm.k₀ then (xf a).length else 0) *
            (Pv p (xf a) + 1) ^ k.val) henv fun k _ => ?_)
      (PN.mul (F.gl.vH henv) (PN.lit _ henv)))
  refine PN.mul ?_ (PN.pow henv (F.vbase henv) k.val)
  by_cases hk : k = kEquiv tm tm.k₀
  · simp only [if_pos hk]
    exact F.gl.vn henv
  · simp only [if_neg hk]
    exact PN.lit 0 henv

def dispatchE (d : ℕ) (te : Expr EF) : Emitter :=
  listE (Finset.univ : Finset tm.Λ).toList fun l =>
    iteE (eqX (elE tm d) (.lit (.nat (labelIndex tm (some l)))))
      (listE (Finset.univ : Finset tm.σ).toList fun v =>
        iteE (eqX (evE tm d) (.lit (.nat (varEquiv tm v).val)))
          (simAllE tm d te l v) (fun ae => ae))
      (fun ae => ae)

theorem emit_dispatch (F : Fr tm p μ D env xf s d) (ht : PN m μ D env te t) :
    Emit m μ D env (dispatchE tm d te)
      (fun a => dispatchB tm p (xf a) (s a) (t a)) := by
  refine intro_frame fun henv => ?_
  refine Emit.list _ (f := fun l a =>
    if elOf tm p (xf a) (s a) = labelIndex tm (some l) then
      (Finset.univ : Finset tm.σ).toList.flatMap fun v =>
        if evOf tm p (xf a) (s a) = (varEquiv tm v).val then
          simAllB tm p (xf a) (s a) (t a) l v else []
    else []) fun l _ => ?_
  refine Emit.ifEq (F.vel henv) (PN.lit _ henv) ?_ Emit.nil
  have F1 := F.restrict (D' := fun a => D a ∧
    elOf tm p (xf a) (s a) = labelIndex tm (some l)) fun _ h => h.1
  have henv1 : Poly μ (fun a => D a ∧
      elOf tm p (xf a) (s a) = labelIndex tm (some l))
      (fun a => frameSize (env a)) := henv.restrict fun _ h => h.1
  refine Emit.list _ (f := fun v a =>
    if evOf tm p (xf a) (s a) = (varEquiv tm v).val then
      simAllB tm p (xf a) (s a) (t a) l v else []) fun v _ => ?_
  refine Emit.ifEq (F1.vev henv1) (PN.lit _ henv1) ?_ Emit.nil
  exact emit_simAll tm p (F1.restrict fun _ h => h.1)
    (ht.restrict fun _ h => h.1.1) l v

def transE (d : ℕ) (te : Expr EF) : Emitter :=
  iteE (eqX (sE d) (.lit (.nat 0)))
    (iteE (eqX te (startTargetE tm d))
      (regE tm d fun k je => startBodyE tm eIn (d + 2) k je) (bitsE falseB))
    (iteE (eqX (sE d) (.lit (.nat 1)))
      (iteE (eqX te (.lit (.nat 1))) (keepAllE tm d) (bitsE falseB))
      (iteE (eqX (sE d) (.lit (.nat 2)))
        (iteE (eqX te (.lit (.nat 2))) (keepAllE tm d) (bitsE falseB))
        (iteE (eqX (elE tm d) (.lit (.nat 0)))
          (haltedE tm eOut d te) (dispatchE tm d te))))

theorem emit_trans (F : Fr tm p μ D env xf s d) (ht : PN m μ D env te t) :
    Emit m μ D env (transE tm eIn eOut d te)
      (fun a => transB tm eIn eOut p (xf a) (s a) (t a)) := by
  refine intro_frame fun henv => ?_
  refine Emit.ifEq (F.vs henv) (PN.lit 0 henv) ?_ ?_
  · have F1 := F.restrict (D' := fun a => D a ∧ s a = 0) fun _ h => h.1
    have henv1 : Poly μ (fun a => D a ∧ s a = 0) (fun a => frameSize (env a)) :=
      henv.restrict fun _ h => h.1
    refine Emit.ifEq (ht.restrict fun _ h => h.1) (vstartTarget tm p F1 henv1) ?_
      (Emit.bits _)
    have F2 := F1.restrict (D' := fun a => (D a ∧ s a = 0) ∧
      t a = startTarget tm p (xf a)) fun _ h => h.1
    exact emit_reg tm p F2.gl (f := fun a => startB tm eIn p (xf a))
      fun k acc _ _ hj =>
        emit_startBody tm eIn p (F2.gl.enter (fun a => Pv p (xf a)) acc) k hj
  set D1 : C → Prop := fun a => D a ∧ ¬s a = 0
  have F1 : Fr tm p μ D1 env xf s d := F.restrict fun _ h => h.1
  have henv1 : Poly μ D1 (fun a => frameSize (env a)) := henv.restrict fun _ h => h.1
  have ht1 : PN m μ D1 env te t := ht.restrict fun _ h => h.1
  refine Emit.ifEq (F1.vs henv1) (PN.lit 1 henv1) ?_ ?_
  · refine Emit.ifEq (ht1.restrict fun _ h => h.1)
      (PN.lit 1 (henv1.restrict fun _ h => h.1)) ?_ (Emit.bits _)
    exact emit_keepAll tm p (F1.gl.restrict fun _ h => h.1.1)
  set D2 : C → Prop := fun a => D1 a ∧ ¬s a = 1
  have F2 : Fr tm p μ D2 env xf s d := F1.restrict fun _ h => h.1
  have henv2 : Poly μ D2 (fun a => frameSize (env a)) := henv1.restrict fun _ h => h.1
  have ht2 : PN m μ D2 env te t := ht1.restrict fun _ h => h.1
  refine Emit.ifEq (F2.vs henv2) (PN.lit 2 henv2) ?_ ?_
  · refine Emit.ifEq (ht2.restrict fun _ h => h.1)
      (PN.lit 2 (henv2.restrict fun _ h => h.1)) ?_ (Emit.bits _)
    exact emit_keepAll tm p (F2.gl.restrict fun _ h => h.1.1)
  set D3 : C → Prop := fun a => D2 a ∧ ¬s a = 2
  have F3 : Fr tm p μ D3 env xf s d := F2.restrict fun _ h => h.1
  have henv3 : Poly μ D3 (fun a => frameSize (env a)) := henv2.restrict fun _ h => h.1
  have ht3 : PN m μ D3 env te t := ht2.restrict fun _ h => h.1
  refine Emit.ifEq (F3.vel henv3) (PN.lit 0 henv3) ?_ ?_
  · exact emit_halted tm eOut p (F3.restrict fun _ h => h.1)
      (ht3.restrict fun _ h => h.1)
  · exact emit_dispatch tm p (F3.restrict fun _ h => h.1)
      (ht3.restrict fun _ h => h.1)

/-! ### The whole output -/

def finalsE : Emitter :=
  loopE 0 fun qe => iteE (eqX qe (.lit (.nat 2)))
    (bitsE [true, false]) (bitsE [true, true])

theorem emit_finals (G : Gl tm p μ D env xf 0) :
    Emit m μ D env finalsE
      (fun a => (List.range (Qv tm p (xf a))).flatMap finalB) := by
  refine Emit.loop (c := 0) (N := fun a => Qv tm p (xf a))
    (f := fun _ j => finalB j) G.pQ (fun a ha => G.get 0 a ha)
    fun acc _ qe hq => ?_
  refine intro_frame fun henv => ?_
  exact Emit.ifEq hq (PN.lit 2 henv) (Emit.bits _) (Emit.bits _)

def targetsE : Emitter :=
  loopE 2 fun te => seqE (bitsE [true]) (seqE (transE tm eIn eOut 4 te) (bitsE [false]))

def rowsE : Emitter :=
  loopE 0 fun _ => seqE (bitsE [true, true])
    (seqE (targetsE tm eIn eOut) (bitsE [false, false]))

theorem emit_rows (G : Gl tm p μ D env xf 0) :
    Emit m μ D env (rowsE tm eIn eOut)
      (fun a => (List.range (Qv tm p (xf a))).flatMap (rowB tm eIn eOut p (xf a))) := by
  refine Emit.loop (c := 0) (N := fun a => Qv tm p (xf a))
    (f := fun a s => rowB tm eIn eOut p (xf a) s) G.pQ (fun a ha => G.get 0 a ha)
    fun acc _ _ _ => ?_
  set N : C → ℕ := fun a => Qv tm p (xf a) with hN
  set D1 : C × ℕ → Prop := fun q => D q.1 ∧ q.2 < N q.1 with hD1
  set s1 : C × ℕ → ℕ := fun q => N q.1 - 1 - q.2 with hs1
  have F1 : Fr tm p (fun q : C × ℕ => μ q.1) D1
      (fun q => .nat q.2 :: acc q :: env q.1) (fun q => xf q.1) s1 2 := by
    refine ⟨G.enter N acc, le_rfl, fun q hq => ?_, fun q hq => ?_⟩
    · have h2 : q.2 < N q.1 := hq.2
      have e : Qv tm p (xf q.1) - 1 - s1 q = q.2 := by
        simp only [hs1, hN] at h2 ⊢
        omega
      rw [e]
      rfl
    · have h2 : q.2 < N q.1 := hq.2
      simp only [hs1, hN] at h2 ⊢
      omega
  have inner : Emit m (fun q : C × ℕ => μ q.1) D1
      (fun q => .nat q.2 :: acc q :: env q.1) (targetsE tm eIn eOut)
      (fun q => (List.range (N q.1)).flatMap fun t =>
        [true] ++ transB tm eIn eOut p (xf q.1) (s1 q) t ++ [false]) := by
    refine Emit.loop (c := 2) (N := fun q => N q.1)
      (f := fun q t => [true] ++ transB tm eIn eOut p (xf q.1) (s1 q) t ++ [false])
      F1.gl.pQ (fun q hq => F1.gl.get 0 q hq) fun acc2 _ te ht => ?_
    have F2 := F1.enter (fun q => N q.1) acc2
    refine (Emit.append (Emit.bits [true])
      (Emit.append (emit_trans tm eIn eOut p F2 ht) (Emit.bits [false]))).congr
        fun r _ => by rw [List.append_assoc]
  refine (Emit.append (Emit.bits [true, true])
    (Emit.append inner (Emit.bits [false, false]))).congr fun q _ => ?_
  rfl

def outE : Emitter :=
  seqE (bitsE (headerB tm)) (seqE (natE (.var 0)) (seqE (natE (.var 2))
    (seqE (bitsE (BinaryCodec.writeNat 0))
      (seqE finalsE (seqE (bitsE [false])
        (seqE (rowsE tm eIn eOut) (bitsE [false])))))))

theorem emit_out (G : Gl tm p μ D env xf 0) :
    Emit m μ D env (outE tm eIn eOut) (fun a => outB tm eIn eOut p (xf a)) := by
  refine intro_frame fun henv => ?_
  refine (Emit.append (Emit.bits (headerB tm))
    (Emit.append (Emit.nat (G.vQ henv))
      (Emit.append (Emit.nat (G.vR henv))
        (Emit.append (Emit.bits (BinaryCodec.writeNat 0))
          (Emit.append (emit_finals tm p G)
            (Emit.append (Emit.bits [false])
              (Emit.append (emit_rows tm eIn eOut p G)
                (Emit.bits [false])))))))).congr fun a _ => ?_
  simp only [outB, List.append_assoc]

def mainE (cs : List ℕ) : Expr EF :=
  .letE (lengthX (.var 0))
    (.letE (hornerX (.var 0) cs)
      (.letE (mulX (.lit (.nat (K tm))) (.var 0))
        (.letE (powX (.op .succ [.var 1]) (K tm))
          (.letE (addX (.lit (.nat 3))
              (mulX (.lit (.nat ((L tm + 1) * S tm))) (.var 0)))
            (outE tm eIn eOut (.lit (.list [])))))))

theorem outB_polyTime : PolyTimeComputable (outB tm eIn eOut p) := by
  obtain ⟨cs, hcs⟩ := exists_horner p
  set m := mainE tm eIn eOut cs with hm
  set μ : List Bool → ℕ := fun x => x.length with hμ
  set D : List Bool → Prop := fun _ => True with hD
  have pm : Poly μ D (fun x => x.length) := Poly.measure
  -- the entry environment
  set e0 : List Bool → List V := fun x => [bitsV x] with he0
  have f0 : Poly μ D (fun x => frameSize (e0 x)) :=
    (((Poly.const 2).mul pm).add (Poly.const 3)).mono fun x _ => by
      have := size_bitsV_le x
      simp only [he0, frameSize, List.length_cons, List.length_nil, sizeCons, sizeNil]
      omega
  have h1 : PN m μ D e0 (lengthX (.var 0)) (fun x => x.length) :=
    (PN.length (vs := fun x => bitL x) (xe := .var 0) trivial
      (PB.var f0 fun _ _ => rfl)).congr fun x _ => by simp [bitL]
  set e1 : List Bool → List V := fun x => .nat x.length :: e0 x with he1
  have f1 : Poly μ D (fun x => frameSize (e1 x)) := h1.eval.env_cons
  have v1 : PN m μ D e1 (.var 0) (fun x => x.length) := PN.var f1 pm fun _ _ => rfl
  have h2 : PN m μ D e1 (hornerX (.var 0) cs) (fun x => Pv p x) :=
    (PN.hornerE' f1 v1 cs).congr fun x _ => hcs _
  set e2 : List Bool → List V := fun x => .nat (Pv p x) :: e1 x with he2
  have f2 : Poly μ D (fun x => frameSize (e2 x)) := h2.eval.env_cons
  have v2 : PN m μ D e2 (.var 0) (fun x => Pv p x) := PN.var f2 h2.poly fun _ _ => rfl
  have h3 : PN m μ D e2 (mulX (.lit (.nat (K tm))) (.var 0)) (fun x => Rv tm p x) :=
    PN.mul (PN.lit _ f2) v2
  set e3 : List Bool → List V := fun x => .nat (Rv tm p x) :: e2 x with he3
  have f3 : Poly μ D (fun x => frameSize (e3 x)) := h3.eval.env_cons
  have v3 : PN m μ D e3 (.var 1) (fun x => Pv p x) := PN.var f3 h2.poly fun _ _ => rfl
  have h4 : PN m μ D e3 (powX (.op .succ [.var 1]) (K tm)) (fun x => Hv tm p x) :=
    PN.pow f3 (PN.succ v3) (K tm)
  set e4 : List Bool → List V := fun x => .nat (Hv tm p x) :: e3 x with he4
  have f4 : Poly μ D (fun x => frameSize (e4 x)) := h4.eval.env_cons
  have v4 : PN m μ D e4 (.var 0) (fun x => Hv tm p x) := PN.var f4 h4.poly fun _ _ => rfl
  have h5 : PN m μ D e4
      (addX (.lit (.nat 3)) (mulX (.lit (.nat ((L tm + 1) * S tm))) (.var 0)))
      (fun x => Qv tm p x) :=
    PN.add (PN.lit 3 f4) (PN.mul (PN.lit _ f4) v4)
  set e5 : List Bool → List V := fun x => .nat (Qv tm p x) :: e4 x with he5
  have f5 : Poly μ D (fun x => frameSize (e5 x)) := h5.eval.env_cons
  have G : Gl tm p μ D e5 (fun x => x) 0 := ⟨fun _ => rfl, fun _ _ => rfl⟩
  have hnil : PB (encProg m) μ D e5 (.lit (.list [])) (fun _ => .list []) :=
    PB.lit _ f5
  obtain ⟨ha, hb⟩ := (emit_out tm eIn eOut p (m := m) G f5).2 (.lit (.list []))
    (fun _ => []) trivial hnil
  have hbody : PB (encProg m) μ D e0 m (fun x => bitsV (outB tm eIn eOut p x)) := by
    have hb' : PB (encProg m) μ D e5 (outE tm eIn eOut (.lit (.list [])))
        (fun x => bitsV (outB tm eIn eOut p x)) :=
      hb.congr fun x _ => by simp [bitsV_eq]
    exact PB.letE h1.eval (PB.letE h2.eval (PB.letE h3.eval (PB.letE h4.eval
      (PB.letE h5.eval hb'))))
  have hall : Runtime.AllowedExpr m := by
    exact ⟨h1.allowed, h2.allowed, h3.allowed, h4.allowed, h5.allowed, ha⟩
  exact polyTime_of_PB (encProg m) (encProg_allowed m hall) rfl _ hbody

end

end RegisterAutomata.PSpace.Hard.Encoder
