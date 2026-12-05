import RegisterAutomata.PSpace.Lang.Runtime.ValueEncoding
import RegisterAutomata.PSpace.Machine.Exec

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

inductive DataKey
  | input
  | output
  | env
  | values
  | restore
  | copy
  | depth
  deriving Fintype, DecidableEq

abbrev DataKey.Alphabet : DataKey → Type
  | .input | .output => Bool
  | .env | .values | .restore | .copy => VTok
  | .depth => Unit

instance (k : DataKey) : Fintype k.Alphabet := by
  cases k <;> simp [DataKey.Alphabet] <;> infer_instance

instance (k : DataKey) : DecidableEq k.Alphabet := by
  cases k <;> simp [DataKey.Alphabet] <;> infer_instance

def dataLayout : Layout where
  K := DataKey
  Γ := DataKey.Alphabet
  k₀ := .input
  k₁ := .output

def encodeValues (xs : List V) : List VTok :=
  xs.flatMap encodeV

@[simp] theorem encodeValues_nil : encodeValues [] = [] := rfl

@[simp] theorem encodeValues_cons (v : V) (vs : List V) :
    encodeValues (v :: vs) = encodeV v ++ encodeValues vs := rfl

theorem encodeValues_append (xs ys : List V) :
    encodeValues (xs ++ ys) = encodeValues xs ++ encodeValues ys := by
  simp [encodeValues, List.flatMap_append]

@[simp] theorem encodeValues_length (xs : List V) :
    (encodeValues xs).length = encodedValuesSize xs := by
  simp [encodeValues, encodedValuesSize, List.length_flatMap]

def dataStacks (input output : List Bool) (env values restore copy : List V)
    (depth : ℕ) : Stacks dataLayout
  | .input => input
  | .output => output
  | .env => encodeValues env
  | .values => encodeValues values
  | .restore => encodeValues restore
  | .copy => encodeValues copy
  | .depth => List.replicate depth ()

@[simp] theorem dataStacks_input (input output : List Bool)
    (env values restore copy : List V) (depth : ℕ) :
    dataStacks input output env values restore copy depth .input = input := rfl

@[simp] theorem dataStacks_output (input output : List Bool)
    (env values restore copy : List V) (depth : ℕ) :
    dataStacks input output env values restore copy depth .output = output := rfl

@[simp] theorem dataStacks_env (input output : List Bool)
    (env values restore copy : List V) (depth : ℕ) :
    dataStacks input output env values restore copy depth .env = encodeValues env := rfl

@[simp] theorem dataStacks_values (input output : List Bool)
    (env values restore copy : List V) (depth : ℕ) :
    dataStacks input output env values restore copy depth .values = encodeValues values := rfl

@[simp] theorem dataStacks_restore (input output : List Bool)
    (env values restore copy : List V) (depth : ℕ) :
    dataStacks input output env values restore copy depth .restore = encodeValues restore := rfl

@[simp] theorem dataStacks_copy (input output : List Bool)
    (env values restore copy : List V) (depth : ℕ) :
    dataStacks input output env values restore copy depth .copy = encodeValues copy := rfl

@[simp] theorem dataStacks_depth (input output : List Bool)
    (env values restore copy : List V) (depth : ℕ) :
    dataStacks input output env values restore copy depth .depth = List.replicate depth () := rfl

@[simp] theorem dataStacks_total (input output : List Bool)
    (env values restore copy : List V) (depth : ℕ) :
    total dataLayout (dataStacks input output env values restore copy depth) =
      input.length + output.length + encodedValuesSize env + encodedValuesSize values +
        encodedValuesSize restore + encodedValuesSize copy + depth := by
  classical
  have huniv : (@Finset.univ DataKey dataLayout.fintypeK : Finset DataKey) =
      {.input, .output, .env, .values, .restore, .copy, .depth} := by
    ext k
    cases k <;> decide
  simp [total, huniv, dataLayout, dataStacks]
  omega

def writeTokensProg {L : Layout} (k : L.K) (tokens : List (L.Γ k)) : Prog L where
  Label := Fin (tokens.length + 1)
  Var := Unit
  main := ⟨0, by omega⟩
  initial := ()
  code j :=
    if h : j.val < tokens.length then
      TM2.Stmt.push k
        (fun _ => tokens.reverse.get ⟨j.val, by simpa using h⟩)
        (TM2.Stmt.goto fun _ => ⟨j.val + 1, by omega⟩)
    else
      TM2.Stmt.halt

def writeTokensStacks {L : Layout} (k : L.K) (tokens : List (L.Γ k))
    (s : Stacks L) : Stacks L :=
  Function.update s k (tokens ++ s k)

private theorem total_update_append {L : Layout} (s : Stacks L) (k : L.K)
    (xs : List (L.Γ k)) :
    total L (Function.update s k (xs ++ s k)) = total L s + xs.length := by
  classical
  let f : L.K → ℕ := fun q => (s q).length
  have hfun : (fun q => ((Function.update s k (xs ++ s k)) q).length) =
      Function.update f k ((xs ++ s k).length) := by
    funext q
    by_cases hq : q = k
    · subst q
      simp [f]
    · simp [hq, f]
  simp only [total, hfun]
  rw [Finset.sum_update_of_mem (Finset.mem_univ k)]
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ k)]
  simp only [Finset.sdiff_singleton_eq_erase, List.length_append, f]
  omega

@[simp] theorem writeTokensStacks_total {L : Layout} (k : L.K)
    (tokens : List (L.Γ k)) (s : Stacks L) :
    total L (writeTokensStacks k tokens s) = total L s + tokens.length := by
  exact total_update_append s k tokens

private def writeTokensPrefix {L : Layout} (k : L.K) (tokens : List (L.Γ k))
    (s : Stacks L) (j : ℕ) : Stacks L :=
  Function.update s k ((tokens.reverse.take j).reverse ++ s k)

private theorem writeTokensPrefix_total {L : Layout} (k : L.K)
    (tokens : List (L.Γ k)) (s : Stacks L) (j : ℕ) (hj : j ≤ tokens.length) :
    total L (writeTokensPrefix k tokens s j) = total L s + j := by
  rw [writeTokensPrefix, total_update_append]
  simp [List.length_take, hj]

private def writeTokensCfg {L : Layout} (k : L.K) (tokens : List (L.Γ k))
    (s : Stacks L) (j : ℕ) (hj : j ≤ tokens.length) : (compile (writeTokensProg k tokens)).Cfg where
  l := some ⟨j, by omega⟩
  var := ()
  stk := writeTokensPrefix k tokens s j

private theorem writeTokensCfg_zero {L : Layout} (k : L.K)
    (tokens : List (L.Γ k)) (s : Stacks L) :
    startCfg (writeTokensProg k tokens) s = writeTokensCfg k tokens s 0 (by omega) := by
  simp [startCfg, writeTokensProg, writeTokensCfg, writeTokensPrefix]

private theorem writeTokensCfg_step {L : Layout} (k : L.K)
    (tokens : List (L.Γ k)) (s : Stacks L) (j : ℕ) (hj : j < tokens.length) :
    (compile (writeTokensProg k tokens)).step
        (writeTokensCfg k tokens s j (by omega)) =
      some (writeTokensCfg k tokens s (j + 1) (by omega)) := by
  have hrev : j < tokens.reverse.length := by simpa using hj
  have htake := List.take_concat_get' tokens.reverse j hrev
  simp [compile, writeTokensProg, writeTokensCfg, writeTokensPrefix, Turing.TM2.step,
    hj, ← htake]
  congr 1
  congr 1
  funext q
  by_cases hq : q = k
  · subst q
    simp [Function.update]
  · simp [Function.update, hq]

private theorem writeTokensCfg_halt {L : Layout} (k : L.K)
    (tokens : List (L.Γ k)) (s : Stacks L) :
    (compile (writeTokensProg k tokens)).step
        (writeTokensCfg k tokens s tokens.length (by omega)) =
      some (haltCfg (writeTokensProg k tokens) (writeTokensStacks k tokens s)) := by
  have ht : tokens.reverse.take tokens.length = tokens.reverse := by simp
  simp [compile, writeTokensProg, writeTokensCfg, writeTokensPrefix, writeTokensStacks,
    haltCfg, Turing.TM2.step, ht]
  rfl

private theorem writeTokensProg_machineRun_prefix {L : Layout} (k : L.K)
    (tokens : List (L.Γ k)) (s : Stacks L) (j : ℕ) (hj : j ≤ tokens.length) :
    machineRun (writeTokensProg k tokens) s j =
      some (writeTokensCfg k tokens s j hj) := by
  induction j with
  | zero => simp [machineRun_zero, writeTokensCfg_zero]
  | succ j ih =>
      have hjlt : j < tokens.length := by omega
      rw [machineRun_succ]
      rw [ih (by omega)]
      simpa using writeTokensCfg_step k tokens s j hjlt

theorem writeTokensProg_machineRun {L : Layout} (k : L.K)
    (tokens : List (L.Γ k)) (s : Stacks L) :
    machineRun (writeTokensProg k tokens) s (tokens.length + 1) =
      some (haltCfg (writeTokensProg k tokens) (writeTokensStacks k tokens s)) := by
  rw [machineRun_succ]
  rw [writeTokensProg_machineRun_prefix k tokens s tokens.length (by omega)]
  exact writeTokensCfg_halt k tokens s

theorem writeTokensProg_machineRun_single {L : Layout} (k : L.K)
    (tok : L.Γ k) (s : Stacks L) :
    machineRun (writeTokensProg k [tok]) s 2 =
      some (haltCfg (writeTokensProg k [tok]) (writeTokensStacks k [tok] s)) := by
  simpa using writeTokensProg_machineRun k [tok] s

theorem writeTokensProg_machineRun_after_halt {L : Layout} (k : L.K)
    (tokens : List (L.Γ k)) (s : Stacks L) :
    machineRun (writeTokensProg k tokens) s (tokens.length + 2) = none := by
  rw [show tokens.length + 2 = (tokens.length + 1) + 1 by omega]
  rw [machineRun_succ, writeTokensProg_machineRun]
  rfl

theorem writeTokensProg_exec {L : Layout} (k : L.K)
    (tokens : List (L.Γ k)) (s : Stacks L) :
    Exec (writeTokensProg k tokens) s (writeTokensStacks k tokens s)
      (tokens.length + 1) (total L s + tokens.length) := by
  constructor
  · exact writeTokensProg_machineRun k tokens s
  · intro u c hu
    by_cases hulive : u ≤ tokens.length
    · rw [writeTokensProg_machineRun_prefix k tokens s u hulive] at hu
      have hc : c = writeTokensCfg k tokens s u hulive := Option.some.inj hu.symm
      subst c
      simp only [writeTokensCfg]
      rw [writeTokensPrefix_total k tokens s u hulive]
      omega
    · have hhaltle : tokens.length + 1 ≤ u := by omega
      rcases Nat.eq_or_lt_of_le hhaltle with heq | hafter
      · subst u
        rw [writeTokensProg_machineRun k tokens s] at hu
        have hc : c = haltCfg (writeTokensProg k tokens)
            (writeTokensStacks k tokens s) := Option.some.inj hu.symm
        subst c
        simp only [haltCfg]
        rw [writeTokensStacks_total]
      · have huafter : tokens.length + 2 ≤ u := by omega
        have hnone := machineRun_none_of_le (writeTokensProg k tokens) s
            (writeTokensProg_machineRun_after_halt k tokens s) huafter
        rw [hu] at hnone
        contradiction

end RegisterAutomata.PSpace.Lang.Runtime
