import Vive.Core.CopyBytes.Writes
import Vive.Core.Reference.Primitive.Eval

/-! Reference execution of a single byte-field load or store. -/
namespace Vive.Core
open Reference

/-- A complete load replaces just its destination. A short load leaves
    every slot in place. Neither outcome changes memory. -/
theorem EqualFields.checked_load (descriptor : readByteView s source = .ok view) (cursor : readArg s idx = .ok i) :
    let ok := decide (i.toNat + layout.bytes ≤ view.length)
    runOp policy s m (.byteLoad dst source idx layout) =
      .ok ⟨ok,if ok then s.set! dst (some (.word (view.wordAt m i.toNat layout))) else s,m⟩ := by
  by_cases fits : i.toNat + layout.bytes ≤ view.length
  · simp [runOp,descriptor,cursor,fits,Nat.not_lt.mpr fits,bind,pure,Except.bind,Except.pure]
  · simp [runOp,descriptor,cursor,fits,Nat.lt_of_not_ge fits,bind,pure,Except.bind,Except.pure]

/-- A certified complete read advances without a refusal or memory change. -/
theorem EqualFields.run_field (descriptor : readByteView s source = .ok view) (cursor : readArg s idx = .ok i)
    (fits : i.toNat + layout.bytes ≤ view.length) :
    runOp policy s m (.byteLoad dst source idx layout) =
      .ok ⟨true,s.set! dst (some (.word (view.wordAt m i.toNat layout))),m⟩ := by
  rw [EqualFields.checked_load descriptor cursor]
  simp only [decide_eq_true fits,↓reduceIte]

namespace RepeatedStores

/-- Refusal preserves the entire frame and memory. -/
theorem refused_field (descriptor : readByteView s dst = .ok view)
    (index : readArg s cursor = .ok addr) (read : readArg s value = .ok word)
    (bad : ¬(addr.toNat + layout.bytes ≤ view.length ∧ word ≤ layout.maxValue ∧ view.external)) :
    runOp policy s m (.byteStore dst cursor value layout) = .ok ⟨false,s,m⟩ := by
  have reject : ((decide (addr.toNat + layout.bytes > view.length) ||
      decide (word > layout.maxValue)) || !view.external) = true := by
    by_cases room : addr.toNat + layout.bytes ≤ view.length
    · by_cases fits : word ≤ layout.maxValue
      · have readonly : ¬view.external := fun ext => bad ⟨room,fits,ext⟩
        simp [readonly]
      · simp [UInt64.not_le.mp fits]
    · simp [Nat.lt_of_not_ge room]
  simp only [runOp,descriptor,index,read,reject,↓reduceIte,bind,Except.bind,pure,Except.pure]

/-- An immutable backing cannot receive even a single-byte store. -/
theorem refused_immutable (descriptor : readByteView s dst = .ok view)
    (index : readArg s cursor = .ok addr) (read : readArg s value = .ok word)
    (readonly : ¬ view.external) :
    runOp policy s m (.byteStore dst cursor value layout) = .ok ⟨false,s,m⟩ :=
  refused_field descriptor index read (fun fit => readonly fit.2.2)

/-- The reference store writes exactly the layout's bytes and leaves the slots unchanged. -/
theorem run_store_field (descriptor : readByteView s dst = .ok view)
    (index : readArg s cursor = .ok addr) (read : readArg s value = .ok word)
    (inside : addr.toNat + layout.bytes ≤ view.length) (valueFits : word ≤ layout.maxValue) (external : view.external) :
    runOp policy s m (.byteStore dst cursor value layout) =
      .ok ⟨true,s,writeField view m addr.toNat word layout⟩ := by
  have safe : ¬addr.toNat + layout.bytes > view.length := by omega
  have fitsValue := UInt64.not_lt.mpr valueFits
  simp only [runOp,external,Bool.not_true,Bool.or_false,descriptor,index,read,bind,Except.bind,decide_eq_false safe,decide_eq_false fitsValue,
    Bool.false_or,Bool.false_eq_true,if_false]
  cases layout <;> simp [writeField,CopyBytes.writeBytes,ByteLayout.bytes,Std.Range.forIn_eq_forIn_range',
    List.range',Id.run,bind,pure,Except.bind,Except.pure]

/-- After reading the operands, one decision determines both the outcome
    and the memory visible at the continuation. -/
theorem checked_store (descriptor : readByteView s dst = .ok view)
    (index : readArg s cursor = .ok addr) (read : readArg s value = .ok word) :
    let ok := decide (addr.toNat + layout.bytes ≤ view.length ∧ word ≤ layout.maxValue ∧ view.external)
    runOp policy s m (.byteStore dst cursor value layout) =
      .ok ⟨ok,s,if ok then writeField view m addr.toNat word layout else m⟩ := by
  by_cases good : addr.toNat + layout.bytes ≤ view.length ∧ word ≤ layout.maxValue ∧ view.external
  · simp only [decide_eq_true good,↓reduceIte]
    exact run_store_field descriptor index read good.1 good.2.1 good.2.2
  · simp only [decide_eq_false good,Bool.false_eq_true,↓reduceIte]
    exact refused_field descriptor index read good

end RepeatedStores
end Vive.Core
