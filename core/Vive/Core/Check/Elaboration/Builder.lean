-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.PlaceOperands
import Vive.Core.Check.Continuation
import Vive.Core.ScalarInputs.WordActual
import Vive.Core.ByteLiterals

namespace Vive.Core.Check.Elaboration

/-- Slots and source labels have one allocator for each elaborated procedure.
    Instructions introduced by a call inherit the location of that call. -/
structure Builder extends PlaceOperands.Builder where
  originalArity : Nat
  initializers : Array Line := #[]
  byteLiterals : Array Slot := #[]
  wordLiterals : Std.HashSet UInt64 := {}
  discards : Bool := false
  lines : Array Line := #[]
  calls : Std.TreeMap Nat (Op × Continuation) := {}

@[inline] def Builder.push (b : Builder) (s : Slot) : Builder :=
  {b with toBuilder := b.toBuilder.push s}

@[inline] def Builder.modify (b : Builder) (i : Nat) (f : Slot → Slot)
    (keep : ∀ s, (f s).name = s.name) : Builder :=
  {b with slots := b.slots.modify i f, positions := b.positions.update i f keep}

def Builder.addLine (b : Builder) (line : Line) :=
  {b with lines := (b.lines ++ b.before).push line, before := #[]}

def Builder.literal (b : Builder) (d : Proc) (line : Line) (token : String) : Result (Builder × String) := do
  if token.front == '"' then
    let (name,pool) := ByteLiterals.bind b.byteLiterals (← ByteLiterals.decode token) line.location
    if pool.size == b.byteLiterals.size then return (b,name)
    return ({b.push pool.back! with byteLiterals := pool}, name)
  let some n ← wordLiteral? token | return (b,token)
  let name := ScalarInputs.literalSlot n
  if b.wordLiterals.contains n then return (b,name)
  let updated := b.push {name, ty := .word, location := some d.location}
  return ({updated with wordLiterals := b.wordLiterals.insert n
                        initializers := b.initializers.push {location := d.location, content := ["set",name,toString n]}},name)

def Builder.initial (visible : Proc) : Builder :=
  let slots := visible.slots.toArray
  {slots, originalArity := slots.size}

/-- All calls in the original frame share its name index and ordinal reads. -/
structure Frames (visible : Proc) where
  scope : OperandScope
  caller : Caller
  scope_eq : scope = .ofProc visible
  caller_eq : caller = .ofProc visible

def Frames.ofScope (visible : Proc) (scope : OperandScope) (same : scope = .ofProc visible) : Frames visible :=
  ⟨scope,.indexed visible scope.slots,same,by rw [same]; exact Caller.indexed_eq visible⟩

def Frames.ofProc (visible : Proc) : Frames visible :=
  .ofScope visible (.ofProc visible) rfl

/-- Read a grown frame directly. Its lexical owner and type parameters
    remain those of the visible declaration. -/
@[inline] def Frames.read (f : Frames visible) (b : Builder) : Caller :=
  if b.slots.size == b.originalArity then f.caller else .indexed visible b.slots

end Vive.Core.Check.Elaboration
