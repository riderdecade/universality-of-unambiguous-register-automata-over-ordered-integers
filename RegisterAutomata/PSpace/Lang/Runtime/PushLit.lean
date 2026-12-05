import RegisterAutomata.PSpace.Lang.Runtime.DataEncoding

namespace RegisterAutomata.PSpace.Lang.Runtime

open RegisterAutomata.PSpace.Machine

/-- A finite-control program that pushes the complete encoding of one literal. -/
def pushLitProg (v : V) : Prog dataLayout :=
  writeTokensProg DataKey.values (encodeV v)

theorem pushLit_final_stacks (v : V) (input output : List Bool)
    (env values : List V) :
    writeTokensStacks DataKey.values (encodeV v)
        (dataStacks input output env values [] [] 0) =
      dataStacks input output env (v :: values) [] [] 0 := by
  funext k
  cases k <;>
    simp [writeTokensStacks, dataStacks, Function.update, encodeValues_cons]
  rfl

@[simp] theorem pushLit_initial_total (input output : List Bool)
    (env values : List V) :
    total dataLayout (dataStacks input output env values [] [] 0) =
      input.length + output.length + encodedValuesSize env + encodedValuesSize values := by
  simp [encodedValuesSize]

theorem pushLit_final_total (v : V) (input output : List Bool)
    (env values : List V) :
    total dataLayout (dataStacks input output env (v :: values) [] [] 0) =
      total dataLayout (dataStacks input output env values [] [] 0) + (encodeV v).length := by
  rw [← pushLit_final_stacks v input output env values]
  exact writeTokensStacks_total DataKey.values (encodeV v)
    (dataStacks input output env values [] [] 0)

theorem pushLitProg_exec (v : V) (input output : List Bool)
    (env values : List V) :
    Exec (pushLitProg v)
      (dataStacks input output env values [] [] 0)
      (dataStacks input output env (v :: values) [] [] 0)
      ((encodeV v).length + 1)
      (total dataLayout (dataStacks input output env values [] [] 0) +
        (encodeV v).length) := by
  unfold pushLitProg
  rw [← pushLit_final_stacks v input output env values]
  exact writeTokensProg_exec (L := dataLayout) DataKey.values (encodeV v)
    (dataStacks input output env values [] [] 0)

end RegisterAutomata.PSpace.Lang.Runtime
