-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.PlaceOperands
import Vive.Core.Check.Continuation
import Vive.Core.ScalarInputs.WordActual
import Vive.Core.ByteLiterals
import Vive.Core.ValueInputs

namespace Vive.Core.Check.Elaboration

/-- Slots and source labels have one allocator for each elaborated procedure.
    Instructions introduced by a call inherit the location of that call. -/
structure Builder extends PlaceOperands.Builder where
  originalArity : Nat
  initializers : Array Line := #[]
  byteLiterals : ByteLiterals.Locals := .empty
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
  if ByteLiterals.quoted token then
    let size := b.byteLiterals.data.size
    let (name,pool) := b.byteLiterals.bind (← ByteLiterals.decode token) line.location
    let next := {b with byteLiterals := pool}
    if pool.data.size == size then return (next,name)
    return (next.push pool.data.back!, name)
  let some n ← wordLiteral? token | return (b,token)
  let name := ScalarInputs.literalSlot n
  if b.wordLiterals.contains n then return (b,name)
  let updated := b.push {name, ty := .word, location := some d.location}
  return ({updated with wordLiterals := b.wordLiterals.insert n
                        initializers := b.initializers.push {location := d.location, content := ["set",name,toString n]}},name)

def Builder.initial (visible : Proc) : Builder :=
  let slots := visible.slots.toArray
  {slots, originalArity := slots.size}

/-- Every instruction shares the declaration's field names and the working
    frame's lookup and ordinal reads. Private inputs can rename slots. -/
structure Frames (visible d : Proc) where
  scope : OperandScope
  caller : Caller
  declared : DeclaredSlots d
  scope_eq : scope = .ofProc visible
  caller_eq : caller = .ofProc visible

def Frames.ofScope (scope : OperandScope) (same : scope = .ofProc visible)
    (declared : DeclaredSlots d) : Frames visible d :=
  ⟨scope,.indexed scope.decl scope.slots,declared,same,by rw [same]; exact Caller.indexed_eq visible⟩

def Frames.ofProc (visible d : Proc) : Frames visible d :=
  .ofScope (.ofProc visible) rfl (.direct d)

/-- Reuse the original index unless private copies rename slots. In that
    case only a field path needs a second index of the public declaration. -/
def Frames.ofBody (d : Proc) (scope : OperandScope) (same : scope = .ofProc (ValueInputs.bodyScope d)) :
    Frames (ValueInputs.bodyScope d) d :=
  let declared := if plain : d.valueInputs.isEmpty && d.stagedResults.isEmpty then
    DeclaredSlots.ofScope scope (by simpa [ValueInputs.bodyScope,plain] using same)
  else DeclaredSlots.delayed d
  .ofScope scope same declared

theorem Frames.ofBody_eq (d : Proc) (scope : OperandScope) (same : scope = .ofProc (ValueInputs.bodyScope d)) :
    ofBody d scope same = ofProc (ValueInputs.bodyScope d) d := by
  subst scope
  unfold ofBody ofProc
  dsimp only
  exact congrArg (ofScope (.ofProc (ValueInputs.bodyScope d)) rfl) (DeclaredSlots.eq_direct _)

/-- Read a grown frame directly. Its lexical owner and type parameters
    remain those of the visible declaration. -/
@[inline] def Frames.read (f : Frames visible d) (b : Builder) : Caller :=
  if b.slots.size == b.originalArity then f.caller else .indexed visible b.slots

end Vive.Core.Check.Elaboration
