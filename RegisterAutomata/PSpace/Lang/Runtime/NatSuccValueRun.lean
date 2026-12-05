import RegisterAutomata.PSpace.Lang.Runtime.NatSuccValueCorrect

namespace RegisterAutomata.PSpace.Lang.Runtime

open Turing
open RegisterAutomata.PSpace.Machine

def natSuccValueSuccessCfg {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (boundary : Stacks (vmLayout P)) : NatSuccCfg P :=
  haltCfg (natSuccValueProg P) boundary

private theorem succ_start_boundary {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (n : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    startCfg (natSuccValueProg P)
        (vmBoundaryStacks P input output env (.nat n :: rest) frames) =
      natSuccCfg P (some .outer) natSuccInit input output
        (encodeValues env) (encodeV (.nat n) ++ encodeValues rest) [] [] []
        (encodeFrames P frames) := by
  congr 3

private theorem succ_success_boundary {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (n : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    natSuccValueSuccessCfg P
        (vmBoundaryStacks P input output env (.nat (n + 1) :: rest) frames) =
      natSuccCfg P none natSuccInit input output (encodeValues env)
        (encodeV (.nat (n + 1)) ++ encodeValues rest) [] [] []
        (encodeFrames P frames) := by
  congr 3

theorem natSuccValue_run {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (n : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    machineRun (natSuccValueProg P)
      (vmBoundaryStacks P input output env (.nat n :: rest) frames)
      (natSuccValueTime n) =
    some (natSuccValueSuccessCfg P
      (vmBoundaryStacks P input output env (.nat (n + 1) :: rest) frames)) := by
  change natSuccRunFrom P
      (startCfg (natSuccValueProg P)
        (vmBoundaryStacks P input output env (.nat n :: rest) frames))
      (natSuccValueTime n) = _
  rw [succ_start_boundary, succ_success_boundary]
  cases n with
  | zero =>
      simpa [natSuccValueTime, encodeV, encodeNatPayload,
        RegisterAutomata.BinaryCodec.writeNat, RegisterAutomata.BinaryCodec.payload,
        RegisterAutomata.BinaryBudget.width, width_zero, width_one] using
        succ_zero_run_shape P input output (encodeValues env)
          (encodeValues rest) (encodeFrames P frames)
  | succ n =>
      cases n with
      | zero =>
          have htime : natSuccValueTime 1 = 12 := by
            norm_num [natSuccValueTime, encodeV, encodeNatPayload,
              RegisterAutomata.BinaryCodec.writeNat, RegisterAutomata.BinaryCodec.payload,
              RegisterAutomata.BinaryBudget.width]
          have henc1 : encodeV (.nat 1) =
              [.natOpen, .bit true, .bit false, .bit true, .close] := by
            norm_num [encodeV, encodeNatPayload, RegisterAutomata.BinaryCodec.writeNat,
              RegisterAutomata.BinaryCodec.payload, RegisterAutomata.BinaryBudget.width,
              List.replicate_succ]
          have henc2 : encodeV (.nat 2) =
              [.natOpen, .bit true, .bit true, .bit false,
                .bit false, .bit true, .close] := by
            norm_num [encodeV, encodeNatPayload, RegisterAutomata.BinaryCodec.writeNat,
              RegisterAutomata.BinaryCodec.payload, RegisterAutomata.BinaryBudget.width,
              List.replicate_succ]
          simpa only [htime, henc1, henc2, List.append_assoc] using
            succ_one_run_shape P input output (encodeValues env)
              (encodeValues rest) (encodeFrames P frames)
      | succ k =>
          let value := k + 2
          have hvalue : Nat.succ (Nat.succ k) = value := by simp [value]
          have hwidth : 2 ≤ RegisterAutomata.BinaryBudget.width value :=
            width_at_least_two (by simp [value])
          obtain ⟨d, hd⟩ : ∃ d, RegisterAutomata.BinaryBudget.width value = d + 2 :=
            ⟨RegisterAutomata.BinaryBudget.width value - 2, by omega⟩
          obtain ⟨front, hpayload⟩ :=
            canonical_payload_eq_front_true (n := value) (by simp [value])
          have hfront : front.length = d + 1 := by
            have hlen := RegisterAutomata.BinaryCodec.payload_length
              (RegisterAutomata.BinaryBudget.width value) value
            rw [hpayload, List.length_append] at hlen
            simp only [List.length_cons, List.length_nil, zero_add] at hlen
            omega
          have hpayload' :
              RegisterAutomata.BinaryCodec.payload (d + 2) value = front ++ [true] := by
            rw [← hd]
            exact hpayload
          have hshape := succ_many_run_shape P d front hfront input output
            (encodeValues env) (encodeValues rest) (encodeFrames P frames)
          have hcanonical := carryPayload_canonical_succ value
          subst value
          cases hc : (carryPayload true (front ++ [true])).1
          · have hwcanon := hcanonical.1
            have hpcanon := hcanonical.2
            simp [hc, hd, hpayload'] at hwcanon hpcanon
            simpa [natSuccValueTime, encodeV, encodeNatPayload,
              RegisterAutomata.BinaryCodec.writeNat, hd, hpayload', hfront, hc,
              hwcanon, hpcanon, List.replicate_succ,
              List.map_append, List.append_assoc] using hshape
          · have hwcanon := hcanonical.1
            have hpcanon := hcanonical.2
            simp [hc, hd, hpayload'] at hwcanon hpcanon
            simpa [natSuccValueTime, encodeV, encodeNatPayload,
              RegisterAutomata.BinaryCodec.writeNat, hd, hpayload', hfront, hc,
              hwcanon, hpcanon, List.replicate_succ,
              List.map_append, List.append_assoc] using hshape

theorem natSuccValue_after_halt {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (n : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    machineRun (natSuccValueProg P)
      (vmBoundaryStacks P input output env (.nat n :: rest) frames)
      (natSuccValueTime n + 1) = none := by
  rw [machineRun_succ, natSuccValue_run P n rest env input output frames]
  rfl

theorem natSuccValue_exec {F : Type} [Fintype F] [DecidableEq F]
    (P : Program F) (n : Nat) (rest env : List V)
    (input output : List Bool) (frames : List (Frame P)) :
    Exec (natSuccValueProg P)
      (vmBoundaryStacks P input output env (.nat n :: rest) frames)
      (vmBoundaryStacks P input output env (.nat (n + 1) :: rest) frames)
      (natSuccValueTime n)
      (total (vmLayout P)
          (vmBoundaryStacks P input output env (.nat n :: rest) frames) +
        natSuccValueTime n * (natSuccValueProg P).pushBound) := by
  apply exec_of_exact_run_pushBound
  simpa [natSuccValueSuccessCfg] using
    natSuccValue_run P n rest env input output frames

end RegisterAutomata.PSpace.Lang.Runtime
