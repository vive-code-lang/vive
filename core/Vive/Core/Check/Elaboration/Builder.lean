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

def Builder.frame (b : Builder) (visible : Proc) : Proc :=
  if b.slots.size == b.originalArity then visible else
    let slots := b.slots.toList
    let arity := visible.args.length
    {visible with args := slots.take arity, locals := slots.drop arity}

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

/-- All calls in an unchanged frame share the same operand index. -/
abbrev Frames (visible : Proc) :=
  {read : OperandScope // read = OperandScope.ofProc visible}

def Frames.ofProc (visible : Proc) : Frames visible :=
  ⟨OperandScope.ofProc visible, rfl⟩

@[inline] def Frames.scope (f : Frames visible) (b : Builder) : OperandScope :=
  if b.slots.size == b.originalArity then f.val
  else .fromNames (b.frame visible) b.slots b.positions

theorem Frames.scope_eq (f : Frames visible) (b : Builder) :
    f.scope b = OperandScope.ofProc (b.frame visible) := by
  unfold Frames.scope
  split
  · rename_i eq
    rw [Builder.frame, if_pos eq, f.property]
  · rename_i eq
    apply OperandScope.fromNames_eq
    simp [Builder.frame,eq,Proc.slots]

end Vive.Core.Check.Elaboration
