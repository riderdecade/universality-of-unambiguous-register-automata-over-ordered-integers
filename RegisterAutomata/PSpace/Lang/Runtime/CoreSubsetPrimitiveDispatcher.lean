import RegisterAutomata.PSpace.Lang.Runtime.CoreSubsetDispatcher

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

theorem coreSubset_pushLit_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (value : V)
    (input output : List Bool) (env values : List V) (frames : List (Frame P))
    (hfetch : fetch P pc = .pushLit value)
    (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env values frames)
      ((encodeV value).length + 2) =
    some (coreSubsetCfg P next input output env (value :: values) frames) := by
  have dataExec := pushLitProg_exec value input output env values
  have liftedExec := liftDataProg_exec P dataExec (frames := encodeFrames P frames)
  have hprog : coreMicroProg P pc = liftDataProg P (pushLitProg value) := by
    simp [coreMicroProg, coreMicroRoute, wholePushProg, pushLitProg, hfetch]
  have localRun : machineRun (coreMicroProg P pc)
      (vmBoundaryStacks P input output env values frames) ((encodeV value).length + 1) =
      some (haltCfg (coreMicroProg P pc)
        (vmBoundaryStacks P input output env (value :: values) frames)) := by
    rw [hprog]
    rw [← core_embed_boundary P input output env values frames,
      ← core_embed_boundary P input output env (value :: values) frames]
    exact liftedExec.1
  have microRun := core_micro_cfgRun P pc next (Or.inl ⟨value, hfetch⟩) hnext
    ((encodeV value).length + 1)
    (startCfg (coreMicroProg P pc) (vmBoundaryStacks P input output env values frames))
    (haltCfg (coreMicroProg P pc)
      (vmBoundaryStacks P input output env (value :: values) frames)) localRun
  rw [show (encodeV value).length + 2 = ((encodeV value).length + 1) + 1 by omega,
    core_cfgRun_succ_front]
  rw [core_dispatch_step P pc next (Or.inl ⟨value, hfetch⟩)
    input output env values frames]
  simpa [embedCoreCfg, haltCfg, coreSubsetCfg, coreInitialVar] using microRun

theorem coreSubset_load_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (index : Nat)
    (pre : List V) (value : V) (suffix values : List V) (frames : List (Frame P))
    (hfetch : fetch P pc = .load index) (hindex : index = pre.length)
    (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc [] [] (pre ++ value :: suffix) values frames)
      (2 * encodedValuesSize pre + 3 * (encodeV value).length + 3) =
    some (coreSubsetCfg P next [] [] (pre ++ value :: suffix)
      (value :: values) frames) := by
  subst index
  have dataExec := loadProg_exec pre value suffix values
  have liftedExec := liftDataProg_exec P dataExec (frames := encodeFrames P frames)
  have hprog : coreMicroProg P pc = liftDataProg P (loadProg pre.length) := by
    simp [coreMicroProg, coreMicroRoute, selectedLoadProg, hfetch]
  have localRun : machineRun (coreMicroProg P pc)
      (vmBoundaryStacks P [] [] (pre ++ value :: suffix) values frames)
      (2 * encodedValuesSize pre + 3 * (encodeV value).length + 2) =
      some (haltCfg (coreMicroProg P pc)
        (vmBoundaryStacks P [] [] (pre ++ value :: suffix) (value :: values) frames)) := by
    rw [hprog]
    rw [← core_embed_boundary P [] [] (pre ++ value :: suffix) values frames,
      ← core_embed_boundary P [] [] (pre ++ value :: suffix) (value :: values) frames]
    exact liftedExec.1
  have microRun := core_micro_cfgRun P pc next
    (Or.inr (Or.inl ⟨pre.length, hfetch⟩)) hnext
    (2 * encodedValuesSize pre + 3 * (encodeV value).length + 2)
    (startCfg (coreMicroProg P pc)
      (vmBoundaryStacks P [] [] (pre ++ value :: suffix) values frames))
    (haltCfg (coreMicroProg P pc)
      (vmBoundaryStacks P [] [] (pre ++ value :: suffix) (value :: values) frames)) localRun
  rw [show 2 * encodedValuesSize pre + 3 * (encodeV value).length + 3 =
      (2 * encodedValuesSize pre + 3 * (encodeV value).length + 2) + 1 by omega,
    core_cfgRun_succ_front]
  rw [core_dispatch_step P pc next (Or.inr (Or.inl ⟨pre.length, hfetch⟩))
    [] [] (pre ++ value :: suffix) values frames]
  simpa [embedCoreCfg, haltCfg, coreSubsetCfg, coreInitialVar] using microRun

theorem coreSubset_applyNil_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P)
    (input output : List Bool) (env values : List V) (frames : List (Frame P))
    (hfetch : fetch P pc = .apply .nil 0)
    (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env values frames)
      ((encodeV (.list [])).length + 2) =
    some (coreSubsetCfg P next input output env (.list [] :: values) frames) := by
  have dataExec := pushLitProg_exec (.list []) input output env values
  have liftedExec := liftDataProg_exec P dataExec (frames := encodeFrames P frames)
  have hprog : coreMicroProg P pc = applyNilMicroProg P pc := by
    simp [coreMicroProg, coreMicroRoute, hfetch]
  have localRun : machineRun (coreMicroProg P pc)
      (vmBoundaryStacks P input output env values frames)
      ((encodeV (.list [])).length + 1) =
      some (haltCfg (coreMicroProg P pc)
        (vmBoundaryStacks P input output env (.list [] :: values) frames)) := by
    rw [hprog]
    rw [show applyNilMicroProg P pc = liftDataProg P (pushLitProg (.list [])) by
        simp [applyNilMicroProg, pushLitProg, hfetch]]
    rw [← core_embed_boundary P input output env values frames,
      ← core_embed_boundary P input output env (.list [] :: values) frames]
    exact liftedExec.1
  have microRun := core_micro_cfgRun P pc next
    (Or.inr (Or.inr (Or.inl hfetch))) hnext
    ((encodeV (.list [])).length + 1)
    (startCfg (coreMicroProg P pc)
      (vmBoundaryStacks P input output env values frames))
    (haltCfg (coreMicroProg P pc)
      (vmBoundaryStacks P input output env (.list [] :: values) frames)) localRun
  rw [show (encodeV (.list [])).length + 2 =
      ((encodeV (.list [])).length + 1) + 1 by omega,
    core_cfgRun_succ_front]
  rw [core_dispatch_step P pc next (Or.inr (Or.inr (Or.inl hfetch)))
    input output env values frames]
  simpa [embedCoreCfg, haltCfg, coreSubsetCfg, coreInitialVar] using microRun

theorem coreSubset_applyIsNil_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (xs rest : List V)
    (input output : List Bool) (env : List V) (frames : List (Frame P))
    (hfetch : fetch P pc = .apply .isNil 1)
    (hnext : advance pc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pc input output env (.list xs :: rest) frames)
      ((encodeV (.list xs)).length +
        (encodeV (.nat (if xs.isEmpty then 1 else 0))).length + 3) =
    some (coreSubsetCfg P next input output env
      (.nat (if xs.isEmpty then 1 else 0) :: rest) frames) := by
  have dataExec := applyIsNilDataProg_exec xs rest input output env
  have liftedExec := liftDataProg_exec P dataExec (frames := encodeFrames P frames)
  rw [core_embed_boundary P input output env (.list xs :: rest) frames,
    core_embed_boundary P input output env
      (.nat (if xs.isEmpty then 1 else 0) :: rest) frames] at liftedExec
  have hprog : coreMicroProg P pc = applyIsNilMicroProg P pc := by
    simp [coreMicroProg, coreMicroRoute, hfetch]
  have localRun : machineRun (coreMicroProg P pc)
      (vmBoundaryStacks P input output env (.list xs :: rest) frames)
      ((encodeV (.list xs)).length +
        (encodeV (.nat (if xs.isEmpty then 1 else 0))).length + 2) =
      some (haltCfg (coreMicroProg P pc)
        (vmBoundaryStacks P input output env
          (.nat (if xs.isEmpty then 1 else 0) :: rest) frames)) := by
    rw [hprog]
    simpa [applyIsNilMicroProg] using liftedExec.1
  have microRun := core_micro_cfgRun P pc next
    (Or.inr (Or.inr (Or.inr (Or.inl hfetch)))) hnext
    ((encodeV (.list xs)).length +
      (encodeV (.nat (if xs.isEmpty then 1 else 0))).length + 2)
    (startCfg (coreMicroProg P pc)
      (vmBoundaryStacks P input output env (.list xs :: rest) frames))
    (haltCfg (coreMicroProg P pc)
      (vmBoundaryStacks P input output env
        (.nat (if xs.isEmpty then 1 else 0) :: rest) frames)) localRun
  rw [show (encodeV (.list xs)).length +
      (encodeV (.nat (if xs.isEmpty then 1 else 0))).length + 3 =
      ((encodeV (.list xs)).length +
        (encodeV (.nat (if xs.isEmpty then 1 else 0))).length + 2) + 1 by omega,
    core_cfgRun_succ_front]
  rw [core_dispatch_step P pc next (Or.inr (Or.inr (Or.inr (Or.inl hfetch))))
    input output env (.list xs :: rest) frames]
  simpa [embedCoreCfg, haltCfg, coreSubsetCfg, coreInitialVar] using microRun

theorem coreSubset_jump_step {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (offset : Nat)
    (input output : List Bool) (env values : List V) (frames : List (Frame P))
    (hfetch : fetch P pc = .jump offset) (hnext : advance pc offset = some next) :
    (compile (coreSubsetDispatcher P)).step
      (coreSubsetCfg P pc input output env values frames) =
    some (coreSubsetCfg P next input output env values frames) := by
  simp only [compile_step, Turing.TM2.step, coreSubsetCfg]
  simp [coreSubsetDispatcher, coreDispatchLabel, hfetch, hnext, coreInitialVar]
  rfl

@[simp] private theorem core_encodeV_nat_zero :
    encodeV (.nat 0) =
      [.natOpen, .bit true, .bit false, .bit false, .close] := by
  simp [encodeV, encodeNatPayload, RegisterAutomata.BinaryCodec.writeNat,
    RegisterAutomata.BinaryBudget.width, RegisterAutomata.BinaryCodec.payload]

@[simp] private theorem core_encodeV_nat_one :
    encodeV (.nat 1) =
      [.natOpen, .bit true, .bit false, .bit true, .close] := by
  simp [encodeV, encodeNatPayload, RegisterAutomata.BinaryCodec.writeNat,
    RegisterAutomata.BinaryBudget.width, RegisterAutomata.BinaryCodec.payload]

@[simp] private theorem core_update_boundary_values {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (input output : List Bool)
    (env oldValues newValues : List V) (frames : List (Frame P)) :
    Function.update (vmBoundaryStacks P input output env oldValues frames)
        .values (encodeValues newValues) =
      vmBoundaryStacks P input output env newValues frames := by
  funext key
  cases key <;> simp [vmBoundaryStacks, vmStacks, Function.update]

private theorem core_boundary_nat_zero {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env rest : List V)
    (frames : List (Frame P)) :
    vmBoundaryStacks P input output env (.nat 0 :: rest) frames =
      Function.update (vmBoundaryStacks P input output env rest frames) .values
        ([.natOpen, .bit true, .bit false, .bit false, .close] ++
          encodeValues rest) := by
  funext key
  cases key <;> simp [vmBoundaryStacks, vmStacks, Function.update, encodeValues_cons]
  all_goals rfl

private theorem core_boundary_nat_one {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (input output : List Bool) (env rest : List V)
    (frames : List (Frame P)) :
    vmBoundaryStacks P input output env (.nat 1 :: rest) frames =
      Function.update (vmBoundaryStacks P input output env rest frames) .values
        ([.natOpen, .bit true, .bit false, .bit true, .close] ++
          encodeValues rest) := by
  funext key
  cases key <;> simp [vmBoundaryStacks, vmStacks, Function.update, encodeValues_cons]
  all_goals rfl

theorem coreSubset_branch_step {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pc next : PC P) (falseOffset : Nat) (b : Bool)
    (input output : List Bool) (env rest : List V) (frames : List (Frame P))
    (hfetch : fetch P pc = .branch falseOffset)
    (hadvance : advance pc (if b then 1 else falseOffset) = some next) :
    (compile (coreSubsetDispatcher P)).step
      (coreSubsetCfg P pc input output env
        (.nat (if b then 1 else 0) :: rest) frames) =
    some (coreSubsetCfg P next input output env rest frames) := by
  have hstk :
      Function.update (vmBoundaryStacks P input output env rest frames)
          .values (encodeValues rest) =
        vmBoundaryStacks P input output env rest frames :=
    core_update_boundary_values P input output env rest rest frames
  simp only [compile_step, Turing.TM2.step, coreSubsetCfg]
  have hcode : (coreSubsetDispatcher P).code (coreDispatchLabel pc) =
      coreBranchStmt P pc
        (advance pc falseOffset) (advance pc 1) := by
    simp [coreSubsetDispatcher, coreDispatchLabel, coreSelectedBranchStmt, hfetch]
  rw [hcode]
  cases b with
  | false =>
      simp only [Bool.false_eq_true, if_false] at hadvance ⊢
      have ha : advance pc falseOffset = some next := by simpa using hadvance
      rw [core_boundary_nat_zero, ha]
      simp only [vmLayout] at *
      with_reducible_and_instances
        simp [Turing.TM2.stepAux, coreBranchStmt, coreExpectAndPop,
          coreChooseBranch, coreBranchGoto, coreBranchFailStmt, coreTokenIs,
          coreBranchProject, coreBranchEmbed, Function.update]
      rw [hstk]
      rfl
  | true =>
      simp only [if_true] at hadvance ⊢
      have ha : advance pc 1 = some next := by simpa using hadvance
      rw [core_boundary_nat_one, ha]
      simp only [vmLayout] at *
      with_reducible_and_instances
        simp [Turing.TM2.stepAux, coreBranchStmt, coreExpectAndPop,
          coreChooseBranch, coreBranchGoto, coreBranchFailStmt, coreTokenIs,
          coreBranchProject, coreBranchEmbed, Function.update]
      rw [hstk]
      rfl

theorem coreSubset_branch_advance_none {F : Type} [Fintype F]
    [DecidableEq F] (P : Program F) (pc : PC P) (falseOffset : Nat) (b : Bool)
    (input output : List Bool) (env rest : List V) (frames : List (Frame P))
    (hfetch : fetch P pc = .branch falseOffset)
    (hadvance : advance pc (if b then 1 else falseOffset) = none) :
    (compile (coreSubsetDispatcher P)).step
      (coreSubsetCfg P pc input output env
        (.nat (if b then 1 else 0) :: rest) frames) =
    some (coreSubsetFailCfg P pc input output env rest frames) := by
  have hstk :
      Function.update (vmBoundaryStacks P input output env rest frames)
          .values (encodeValues rest) =
        vmBoundaryStacks P input output env rest frames :=
    core_update_boundary_values P input output env rest rest frames
  simp only [compile_step, Turing.TM2.step, coreSubsetCfg, coreSubsetFailCfg]
  have hcode : (coreSubsetDispatcher P).code (coreDispatchLabel pc) =
      coreBranchStmt P pc
        (advance pc falseOffset) (advance pc 1) := by
    simp [coreSubsetDispatcher, coreDispatchLabel, coreSelectedBranchStmt, hfetch]
  rw [hcode]
  cases b with
  | false =>
      simp only [Bool.false_eq_true, if_false] at hadvance ⊢
      have ha : advance pc falseOffset = none := by simpa using hadvance
      rw [core_boundary_nat_zero, ha]
      simp only [vmLayout] at *
      with_reducible_and_instances
        simp [Turing.TM2.stepAux, coreBranchStmt, coreExpectAndPop,
          coreChooseBranch, coreBranchGoto, coreBranchFailStmt, coreTokenIs,
          coreBranchProject, coreBranchEmbed, Function.update]
      rw [hstk]
      rfl
  | true =>
      simp only [if_true] at hadvance ⊢
      have ha : advance pc 1 = none := by simpa using hadvance
      rw [core_boundary_nat_one, ha]
      simp only [vmLayout] at *
      with_reducible_and_instances
        simp [Turing.TM2.stepAux, coreBranchStmt, coreExpectAndPop,
          coreChooseBranch, coreBranchGoto, coreBranchFailStmt, coreTokenIs,
          coreBranchProject, coreBranchEmbed, Function.update]
      rw [hstk]
      rfl

private theorem core_iterate_bind {L : Layout} (Q : Prog L) (time : Nat)
    (current : Option (compile Q).Cfg) :
    (fun cfg => cfg.bind (compile Q).step)^[time] current =
      current.bind fun cfg =>
        (fun next => next.bind (compile Q).step)^[time] (some cfg) := by
  cases current with
  | none => exact core_iterate_none Q time
  | some cfg => rfl

theorem core_cfgRun_add {L : Layout} (Q : Prog L)
    (cfg : (compile Q).Cfg) (first second : Nat) :
    cfgRun Q cfg (first + second) =
      (cfgRun Q cfg first).bind fun middle => cfgRun Q middle second := by
  simp only [cfgRun]
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact core_iterate_bind Q second _

theorem coreSubset_push_jump_load_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pushPc jumpPc loadPc next : PC P) (literal : V)
    (offset : Nat) (pre : List V) (value : V) (suffix values : List V)
    (frames : List (Frame P))
    (hpush : fetch P pushPc = .pushLit literal)
    (hpushNext : advance pushPc 1 = some jumpPc)
    (hjump : fetch P jumpPc = .jump offset)
    (hjumpNext : advance jumpPc offset = some loadPc)
    (hload : fetch P loadPc = .load pre.length)
    (hloadNext : advance loadPc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pushPc [] [] (pre ++ value :: suffix) values frames)
      (((encodeV literal).length + 2) + 1 +
        (2 * encodedValuesSize pre + 3 * (encodeV value).length + 3)) =
    some (coreSubsetCfg P next [] [] (pre ++ value :: suffix)
      (value :: literal :: values) frames) := by
  let pushTime := (encodeV literal).length + 2
  let loadTime := 2 * encodedValuesSize pre + 3 * (encodeV value).length + 3
  have hp := coreSubset_pushLit_run P pushPc jumpPc literal [] []
    (pre ++ value :: suffix) values frames hpush hpushNext
  have hj := coreSubset_jump_step P jumpPc loadPc offset [] []
    (pre ++ value :: suffix) (literal :: values) frames hjump hjumpNext
  have hl := coreSubset_load_run P loadPc next pre.length pre value suffix
    (literal :: values) frames hload rfl hloadNext
  rw [show pushTime + 1 + loadTime = pushTime + (1 + loadTime) by omega,
    core_cfgRun_add]
  rw [hp]
  simp only [Option.bind_some]
  rw [core_cfgRun_add]
  have hjrun : cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P jumpPc [] [] (pre ++ value :: suffix) (literal :: values) frames) 1 =
      some (coreSubsetCfg P loadPc [] [] (pre ++ value :: suffix) (literal :: values) frames) := by
    simpa [cfgRun] using hj
  rw [hjrun]
  simpa [pushTime, loadTime] using hl

theorem coreSubset_push_branch_load_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (pushPc branchPc loadPc next : PC P)
    (falseOffset : Nat) (b : Bool) (pre : List V) (value : V)
    (suffix values : List V) (frames : List (Frame P))
    (hpush : fetch P pushPc = .pushLit (.nat (if b then 1 else 0)))
    (hpushNext : advance pushPc 1 = some branchPc)
    (hbranch : fetch P branchPc = .branch falseOffset)
    (hbranchNext : advance branchPc (if b then 1 else falseOffset) = some loadPc)
    (hload : fetch P loadPc = .load pre.length)
    (hloadNext : advance loadPc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P pushPc [] [] (pre ++ value :: suffix) values frames)
      (((encodeV (.nat (if b then 1 else 0))).length + 2) + 1 +
        (2 * encodedValuesSize pre + 3 * (encodeV value).length + 3)) =
    some (coreSubsetCfg P next [] [] (pre ++ value :: suffix)
      (value :: values) frames) := by
  let boolValue : V := .nat (if b then 1 else 0)
  let pushTime := (encodeV boolValue).length + 2
  let loadTime := 2 * encodedValuesSize pre + 3 * (encodeV value).length + 3
  have hp := coreSubset_pushLit_run P pushPc branchPc boolValue [] []
    (pre ++ value :: suffix) values frames hpush hpushNext
  have hb := coreSubset_branch_step P branchPc loadPc falseOffset b [] []
    (pre ++ value :: suffix) values frames hbranch hbranchNext
  have hl := coreSubset_load_run P loadPc next pre.length pre value suffix
    values frames hload rfl hloadNext
  rw [show pushTime + 1 + loadTime = pushTime + (1 + loadTime) by omega,
    core_cfgRun_add]
  rw [hp]
  simp only [Option.bind_some]
  rw [core_cfgRun_add]
  have hbrun : cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P branchPc [] [] (pre ++ value :: suffix)
        (boolValue :: values) frames) 1 =
      some (coreSubsetCfg P loadPc [] [] (pre ++ value :: suffix) values frames) := by
    simpa [cfgRun, boolValue] using hb
  rw [hbrun]
  simpa [boolValue, pushTime, loadTime] using hl

theorem coreSubset_nil_isNil_branch_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (nilPc isNilPc branchPc next : PC P)
    (rest : List V) (input output : List Bool) (env : List V)
    (frames : List (Frame P))
    (hnil : fetch P nilPc = .apply .nil 0)
    (hnilNext : advance nilPc 1 = some isNilPc)
    (hisNil : fetch P isNilPc = .apply .isNil 1)
    (hisNilNext : advance isNilPc 1 = some branchPc)
    (hbranch : fetch P branchPc = .branch 3)
    (hbranchNext : advance branchPc 1 = some next) :
    cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P nilPc input output env rest frames)
      (((encodeV (.list [])).length + 2) +
        ((encodeV (.list [])).length + (encodeV (.nat 1)).length + 3) + 1) =
    some (coreSubsetCfg P next input output env rest frames) := by
  let nilTime := (encodeV (.list [])).length + 2
  let isNilTime :=
    (encodeV (.list [])).length + (encodeV (.nat 1)).length + 3
  have hn := coreSubset_applyNil_run P nilPc isNilPc input output env rest frames
    hnil hnilNext
  have hi := coreSubset_applyIsNil_run P isNilPc branchPc [] rest input output env frames
    hisNil hisNilNext
  have hi' : cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P isNilPc input output env (.list [] :: rest) frames)
      isNilTime =
      some (coreSubsetCfg P branchPc input output env (.nat 1 :: rest) frames) := by
    simpa [isNilTime] using hi
  have hb := coreSubset_branch_step P branchPc next 3 true input output env rest frames
    hbranch hbranchNext
  rw [show nilTime + isNilTime + 1 = nilTime + (isNilTime + 1) by omega,
    core_cfgRun_add]
  rw [hn]
  simp only [Option.bind_some]
  rw [core_cfgRun_add]
  rw [hi']
  simp only [Option.bind_some]
  have hbrun : cfgRun (coreSubsetDispatcher P)
      (coreSubsetCfg P branchPc input output env (.nat 1 :: rest) frames) 1 =
      some (coreSubsetCfg P next input output env rest frames) := by
    simpa [cfgRun] using hb
  simpa [nilTime, isNilTime] using hbrun

end RegisterAutomata.PSpace.Lang.Runtime
