import RegisterAutomata.Statement.BinaryCodec
import RegisterAutomata.Encoding.BinaryCodec

/-! Lists use a one-bit item marker and a final zero marker. The parser has
explicit fuel, so it is total even on malformed inputs. -/
namespace RegisterAutomata.BinaryCodec

theorem sum_le_list_length {α : Type} (c : Codec α) (f : α → Nat)
    (h : ∀ x, f x ≤ (c.write x).length) (xs : List α) :
    (xs.map f).sum ≤ ((list c).write xs).length := by
  induction xs with
  | nil => simp [list,writeList]
  | cons x xs ih =>
      have hx := h x
      simp only [List.map_cons,List.sum_cons,list,writeList,List.length_cons,List.length_append] at *
      omega

theorem list_length_positive {α : Type} (c : Codec α) (xs : List α) :
    0 < ((list c).write xs).length := by
  have h := writeList_length_lower c xs
  exact lt_of_lt_of_le (by omega) h

end RegisterAutomata.BinaryCodec
