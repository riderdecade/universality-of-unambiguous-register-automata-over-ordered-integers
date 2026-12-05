import RegisterAutomata.Compact.CompactExecutable
import RegisterAutomata.Model.ControlRename

/-! Arithmetic output dimensions for the executable compact compiler.
No finite-cardinality enumeration is used to compute these dimensions. -/
namespace RegisterAutomata.Compact

theorem simCount_eq (q k s : Nat) : simCount q k s = q*(s+2)^k := by
  simp [simCount]

theorem inputCount_eq (a s : Nat) : inputCount a s = a*(s+2) := by
  simp [inputCount]

def arithmeticControl (q k s : Nat) : Fin (q*(s+2)^k+1) ≃ Fin (simCount q k s+1) :=
  finCongr (by rw [simCount_eq])

def arithmeticLetter (a s : Nat) : Fin (a*(s+2)+1) ≃ Fin (inputCount a s+1) :=
  finCongr (by rw [inputCount_eq])

def arithmeticCompile {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) : Automaton (a*(s+2)+1) (q*(s+2)^k+1) (k+1) 0 where
  initial := 0
  final p := (executableCompile spec A).final (arithmeticControl q k s p)
  guard p x t := (executableCompile spec A).guard (arithmeticControl q k s p)
    (arithmeticLetter a s x) (arithmeticControl q k s t)

def arithmeticRename {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) : ControlRename (arithmeticCompile spec A) (executableCompile spec A) where
  control := arithmeticControl q k s
  letter := arithmeticLetter a s
  initial := by apply Fin.ext; rfl
  final _ := rfl
  guard _ _ _ := rfl

theorem arithmetic_accepts_iff {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (w : List (Letter Rat (a*(s+2)+1))) :
    Dense.Accepts (arithmeticCompile spec A) w ↔
      Dense.Accepts (executableCompile spec A) (w.map ((arithmeticRename spec A).input Rat)) :=
  (arithmeticRename spec A).denseAccepts_iff w

theorem arithmetic_unambiguous {a q k c s : Nat} (spec : Prefix.CoreSpec s c)
    (A : Automaton a q k c) (hu : Dense.Unambiguous (executableCompile spec A)) :
    Dense.Unambiguous (arithmeticCompile spec A) :=
  (arithmeticRename spec A).denseUnambiguous hu

theorem arithmetic_pair_equivalent_iff {a q r k j c s : Nat}
    (spec : Prefix.CoreSpec s c) (A : Automaton a q k c) (B : Automaton a r j c) :
    Dense.Equivalent (arithmeticCompile spec A) (arithmeticCompile spec B) ↔
      Dense.Equivalent (executableCompile spec A) (executableCompile spec B) := by
  let ea := arithmeticRename spec A
  let eb := arithmeticRename spec B
  have hi : eb.input Rat = ea.input Rat := rfl
  constructor
  · intro h w
    have hh := h (w.map (ea.symm.input Rat))
    rw [ea.denseAccepts_iff,eb.denseAccepts_iff,hi] at hh
    simpa [List.map_map,Function.comp_def] using hh
  · intro h w
    rw [ea.denseAccepts_iff,eb.denseAccepts_iff,hi]
    exact h _

end RegisterAutomata.Compact
