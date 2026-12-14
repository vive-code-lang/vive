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

/-- After reading the operands, one decision determines both the outcome
    and the memory visible at the continuation. -/
theorem checked_store (descriptor : readByteView s dst = .ok view)
    (index : readArg s cursor = .ok addr) (read : readArg s value = .ok word) :
    let ok := decide (addr.toNat + layout.bytes ≤ view.length ∧ word ≤ layout.maxValue ∧ view.external)
    runOp policy s m (.byteStore dst cursor value layout) =
      .ok ⟨ok,s,if ok then writeField view m addr.toNat word layout else m⟩ := by
  simp only [runOp,descriptor,index,read,bind,pure,Except.bind,Except.pure]

/-- A store reads all three operands and preserves the frame on either edge. -/
theorem store_frame (ran : runOp policy s m (.byteStore dst cursor value layout) = .ok out) :
    ∃ view addr word, readByteView s dst = .ok view ∧ readArg s cursor = .ok addr ∧
      readArg s value = .ok word ∧ out.slots = s := by
  obtain ⟨view,r,more⟩ := Result.bind_ok ran
  obtain ⟨addr,i,more⟩ := Result.bind_ok more
  obtain ⟨word,v,done⟩ := Result.bind_ok more
  cases done
  exact ⟨view,addr,word,r,i,v,rfl⟩

/-- Refusal preserves the entire frame and memory. -/
theorem refused_field (descriptor : readByteView s dst = .ok view)
    (index : readArg s cursor = .ok addr) (read : readArg s value = .ok word)
    (bad : ¬(addr.toNat + layout.bytes ≤ view.length ∧ word ≤ layout.maxValue ∧ view.external)) :
    runOp policy s m (.byteStore dst cursor value layout) = .ok ⟨false,s,m⟩ := by
  rw [checked_store descriptor index read]
  simp only [decide_eq_false bad,Bool.false_eq_true,↓reduceIte]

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
  rw [checked_store descriptor index read]
  simp only [decide_eq_true (And.intro inside (And.intro valueFits external)),↓reduceIte]

end RepeatedStores
end Vive.Core
