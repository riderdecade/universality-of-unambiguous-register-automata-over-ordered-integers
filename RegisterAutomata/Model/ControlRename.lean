import RegisterAutomata.Dense.DenseModel

namespace RegisterAutomata

structure ControlRename {a b q r k c : Nat} (A : Automaton a q k c)
    (B : Automaton b r k c) where
  control : Fin q ≃ Fin r
  letter : Fin a ≃ Fin b
  initial : control A.initial = B.initial
  final : ∀ p, A.final p = B.final (control p)
  guard : ∀ p x t, A.guard p x t = B.guard (control p) (letter x) (control t)

namespace ControlRename
variable {a b q r k c : Nat} {A : Automaton a q k c} {B : Automaton b r k c}

def config (e : ControlRename A B) (D : Type) : Configuration D q k ≃ Configuration D r k :=
  Equiv.prodCongr e.control (Equiv.refl _)
def input (e : ControlRename A B) (D : Type) : Letter D a ≃ Letter D b :=
  Equiv.prodCongr e.letter (Equiv.refl _)
def symm (e : ControlRename A B) : ControlRename B A where
  control := e.control.symm
  letter := e.letter.symm
  initial := by rw [← e.initial]; simp
  final p := by simpa using (e.final (e.control.symm p)).symm
  guard p x t := by simpa using (e.guard (e.control.symm p) (e.letter.symm x) (e.control.symm t)).symm

@[simp] theorem symm_config (e : ControlRename A B) {D : Type} (p : Configuration D q k) :
    e.symm.config D (e.config D p) = p := by cases p; simp [symm,config]
@[simp] theorem config_symm (e : ControlRename A B) {D : Type} (p : Configuration D r k) :
    e.config D (e.symm.config D p) = p := by cases p; simp [symm,config]
@[simp] theorem symm_input (e : ControlRename A B) {D : Type} (p : Letter D a) :
    e.symm.input D (e.input D p) = p := by cases p; simp [symm,input]
@[simp] theorem input_symm (e : ControlRename A B) {D : Type} (p : Letter D b) :
    e.input D (e.symm.input D p) = p := by cases p; simp [symm,input]

theorem run {D : Type} [LT D] (e : ControlRename A B) (cs : Fin c → D)
    {u v : Configuration D q k} {w : List (Letter D a)} {tr : List (Configuration D q k)}
    (h : Run A cs u w tr v) :
    Run B cs (e.config D u) (w.map (e.input D)) (tr.map (e.config D)) (e.config D v) := by
  induction h with
  | nil => exact .nil _
  | cons hs hr ih =>
    apply Run.cons (t := e.config D _) ?_ ih
    simpa only [Step,config,input,Equiv.prodCongr_apply,Equiv.refl_apply,Prod.map,e.guard] using hs

theorem run_iff {D : Type} [LT D] (e : ControlRename A B) (cs : Fin c → D)
    (u v : Configuration D q k) (w : List (Letter D a)) (tr : List (Configuration D q k)) :
    Run A cs u w tr v ↔
      Run B cs (e.config D u) (w.map (e.input D)) (tr.map (e.config D)) (e.config D v) := by
  constructor
  · exact e.run cs
  · intro h
    have hh := e.symm.run cs h
    simpa [List.map_map,Function.comp_def,symm_config,symm_input,List.map_id] using hh

theorem acceptingTrace {D : Type} [LT D] (e : ControlRename A B) (cs : Fin c → D) (z : D)
    {w : List (Letter D a)} {tr : List (Configuration D q k)}
    (h : AcceptingTrace A cs z w tr) :
    AcceptingTrace B cs z (w.map (e.input D)) (tr.map (e.config D)) := by
  obtain ⟨v,hr,hf⟩ := h
  refine ⟨e.config D v, ?_, ?_⟩
  · simpa only [config,Equiv.prodCongr_apply,Equiv.refl_apply,Prod.map,e.initial] using e.run cs hr
  · simpa only [config,Equiv.prodCongr_apply,Equiv.refl_apply,Prod.map] using (e.final v.1).symm.trans hf

theorem acceptingTrace_iff {D : Type} [LT D] (e : ControlRename A B) (cs : Fin c → D) (z : D)
    (w : List (Letter D a)) (tr : List (Configuration D q k)) :
    AcceptingTrace A cs z w tr ↔
      AcceptingTrace B cs z (w.map (e.input D)) (tr.map (e.config D)) := by
  constructor
  · exact e.acceptingTrace cs z
  · intro h
    have hh := e.symm.acceptingTrace cs z h
    simpa [List.map_map,Function.comp_def,symm_config,symm_input,List.map_id] using hh

attribute [local instance] Dense.valueLT

theorem denseAcceptingTrace {a b q r k : Nat} {A : Automaton a q k 0} {B : Automaton b r k 0}
    (e : ControlRename A B) {w : List (Letter Rat a)} {tr : List (Configuration Dense.Value q k)}
    (h : Dense.AcceptingTrace A w tr) :
    Dense.AcceptingTrace B (w.map (e.input Rat)) (tr.map (e.config Dense.Value)) := by
  have hh := e.acceptingTrace Dense.noConstants none h
  simpa only [Dense.AcceptingTrace,Dense.inputWord,List.map_map,Function.comp_def,
    input,Equiv.prodCongr_apply,Equiv.refl_apply,Prod.map,mapLetter] using hh

theorem denseAccepts_iff {a b q r k : Nat} {A : Automaton a q k 0} {B : Automaton b r k 0}
    (e : ControlRename A B) (w : List (Letter Rat a)) :
    Dense.Accepts A w ↔ Dense.Accepts B (w.map (e.input Rat)) := by
  constructor
  · rintro ⟨tr,h⟩; exact ⟨_,e.denseAcceptingTrace h⟩
  · rintro ⟨tr,h⟩
    refine ⟨tr.map (e.symm.config Dense.Value), ?_⟩
    have hh := e.symm.denseAcceptingTrace h
    simpa [List.map_map,Function.comp_def,symm_input,List.map_id] using hh

theorem denseUnambiguous {a b q r k : Nat} {A : Automaton a q k 0} {B : Automaton b r k 0}
    (e : ControlRename A B) (hu : Dense.Unambiguous B) : Dense.Unambiguous A := by
  intro w tr1 tr2 h1 h2
  have he := hu _ _ _ (e.denseAcceptingTrace h1) (e.denseAcceptingTrace h2)
  have hh := congrArg (List.map (e.symm.config Dense.Value)) he
  simpa [List.map_map,Function.comp_def,symm_config,List.map_id] using hh

end ControlRename
end RegisterAutomata
