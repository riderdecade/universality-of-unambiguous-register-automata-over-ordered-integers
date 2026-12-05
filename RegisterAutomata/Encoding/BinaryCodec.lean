import RegisterAutomata.Statement.BinaryCodec
import RegisterAutomata.Encoding.BinaryBudget

/-! Concrete binary fields with a unary width prefix and binary payload.
Decoding consumes exactly one field and preserves every trailing bit. -/
namespace RegisterAutomata.BinaryCodec

theorem pair_length {α β : Type} (a : Codec α) (b : Codec β) (p : α × β) :
    ((pair a b).write p).length = (a.write p.1).length+(b.write p.2).length := by
  simp [pair]

end RegisterAutomata.BinaryCodec
