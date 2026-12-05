import RegisterAutomata.Computability.PostfixComputable

namespace RegisterAutomata.PrimitiveLoops

variable {A X : Type} [Primcodable A] [Primcodable X]

def compare (f : A × X → Bool) (p : (A × A) × X) : Bool :=
  f (p.1.1,p.2) == f (p.1.2,p.2)

theorem compare_primrec (f : A × X → Bool) (hf : Primrec f) : Primrec (compare f) := by
  have hleft : Primrec (fun p : (A × A) × X => f (p.1.1,p.2)) :=
    hf.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have hright : Primrec (fun p : (A × A) × X => f (p.1.2,p.2)) :=
    hf.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  exact (Primrec.dom_bool₂ (fun x y : Bool => x == y)).comp hleft hright

def every (f : A × X → Bool) (p : A × List X) : Bool :=
  p.2.foldr (fun x b => f (p.1,x) && b) true

theorem every_primrec (f : A × X → Bool) (hf : Primrec f) : Primrec (every f) := by
  have hstep : Primrec₂ (fun (p : A × List X) (s : X × Bool) => f (p.1,s.1) && s.2) :=
    (Primrec.dom_bool₂ Bool.and).comp
      (hf.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.snd (Primrec.const true) hstep

end RegisterAutomata.PrimitiveLoops
