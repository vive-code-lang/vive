import Vive.Core.CopyBytes.Writes

/-! Reference execution of a single byte-field load or store. -/
namespace Vive.Core
open Reference

/-- A certified complete read advances without a refusal or memory change. -/
theorem EqualFields.run_field (descriptor : readByteView s source = .ok view) (cursor : readArg s idx = .ok i)
    (fits : i.toNat + layout.bytes ≤ view.length) :
    runOp policy s m (.byteLoad dst source idx layout) =
      .ok ⟨true,s.set! dst (some (.word (view.wordAt m i.toNat layout))),m⟩ := by
  simp [runOp,descriptor,cursor,Nat.not_lt.mpr fits,bind,pure,Except.bind,Except.pure]

namespace RepeatedStores

/-- Byte mutation of one complete, representable field in its original region. -/
def writeField (view : ByteView) (m : Memory) (i : Nat) (word : UInt64) (layout : ByteLayout) : Memory :=
  let bytes := CopyBytes.writeBytes m.regions[view.region]! (view.start+i)
    (fun k => (word >>> (layout.shiftAt k).toUInt64).toUInt8) layout.bytes
  {m with regions := view.region.set m.regions bytes}

/-- An immutable backing cannot receive even a single-byte store. -/
theorem refused_immutable (descriptor : readByteView s dst = .ok view)
    (index : readArg s cursor = .ok addr) (read : readArg s value = .ok word)
    (readonly : ¬ view.external) :
    runOp policy s m (.byteStore dst cursor value layout) = .ok ⟨false,s,m⟩ := by
  simp [runOp,descriptor,index,read,readonly,bind,Except.bind,pure,Except.pure]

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

end RepeatedStores
end Vive.Core
