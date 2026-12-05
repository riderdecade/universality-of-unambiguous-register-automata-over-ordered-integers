import RegisterAutomata.Statement.Encoding
import RegisterAutomata.Encoding.BinaryListCodec
import RegisterAutomata.Dense.DenseCutoffBits

/-! Concrete serialization of the complete original IntegerWire. All indices,
opcode fields, signed constants, flags and nested-list markers are retained.
This file relates input sizes to the length of the encoding. -/
namespace RegisterAutomata.IntegerBinary
open WireAutomaton BinaryCodec

theorem token_length_bound (g : Program) : g.length ≤ (program.write g).length := by
  have h := writeList_length_lower triple g
  exact (Nat.le_succ _).trans h

theorem row_budget_bound (r : List Program) : rowBudget r ≤ (row.write r).length :=
  sum_le_list_length program List.length token_length_bound r

theorem state_budget_bound (r : List (List Program)) : stateBudget r ≤ (stateRow.write r).length :=
  sum_le_list_length row rowBudget row_budget_bound r

theorem table_budget_bound (t : Table) : tableBudget t ≤ (table.write t).length :=
  sum_le_list_length stateRow stateBudget state_budget_bound t

theorem constant_budget_bound (cs : List SignedConstant) :
    BinaryBudget.constantBudget cs ≤ (constants.write cs).length := by
  apply sum_le_list_length constant (fun c => BinaryBudget.width c.2+1)
  intro c
  simp [constant,pair_length,nat,BinaryCodec.bool,writeNat_length]
  omega

theorem encoding_length (p : IntegerWire) : (encode p).length =
    (constants.write p.1).length+(writeNat p.2.1).length+
    (writeNat p.2.2.1.1).length+(writeNat p.2.2.1.2.1).length+
    (writeNat p.2.2.1.2.2).length+((list bool).write p.2.2.2.1).length+
    (table.write p.2.2.2.2).length := by
  simp only [encode,integer,machine,triple,pair_length,nat]
  omega

theorem inputBudget_le_length (p : IntegerWire) : BinaryBudget.inputBudget p ≤ (encode p).length := by
  have ht := table_budget_bound p.2.2.2.2
  have hc := constant_budget_bound p.1
  have hf := list_length_positive bool p.2.2.2.1
  rw [encoding_length]
  simp only [BinaryBudget.inputBudget,writeNat_length]
  omega

theorem compact_widths_in_encoded_length (p : IntegerWire) (h : registerPrecheck p.2.2 = true) :
    BinaryBudget.width (BinaryBudget.controlDimension p) ≤
      BinaryBudget.controlExponent (encode p).length ∧
    BinaryBudget.width (BinaryBudget.alphabetDimension p) ≤
      BinaryBudget.alphabetExponent (encode p).length ∧
    BinaryBudget.width (Dense.equivalenceBound (BinaryBudget.controlDimension p)
      (p.2.2.1.2.1+1) 2 1) ≤ BinaryBudget.cutoffExponent (encode p).length := by
  have hn := inputBudget_le_length p
  have hn2 := Nat.mul_le_mul hn hn
  obtain ⟨hq,ha,_⟩ := BinaryBudget.compact_dimension_widths p h
  have hL := BinaryBudget.compact_cutoff_width p h
  refine ⟨hq.trans ?_,ha.trans ?_,hL.trans ?_⟩
  · unfold BinaryBudget.controlExponent
    nlinarith
  · unfold BinaryBudget.alphabetExponent
    omega
  · unfold BinaryBudget.cutoffExponent BinaryBudget.configExponent BinaryBudget.formExponent
      BinaryBudget.controlExponent
    nlinarith

end RegisterAutomata.IntegerBinary
