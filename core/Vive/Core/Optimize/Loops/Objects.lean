-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.WordUpdate
import Vive.Core.Optimize.Loops.WordPath

namespace Vive.Core.Loops.Ordered

inductive ObjectInput where
  | copy (source : Nat)
  | fill (value : Arg)

inductive ObjectOutput where
  | indexed (view counter finish : Nat)
  | append (buffer : Nat) (lastIndex : Option Nat)

/-- The counter advances explicitly or with the initialized prefix of a
    buffer. A whole-object transfer needs a plain representation. -/
structure ObjectTransfer where
  input : ObjectInput
  destination : ObjectOutput
  limit : Arg
  element : Ty
  shape : ObjectShape
  plain : shape.bytePlain

private structure Read where
  input : ObjectInput
  value : Nat
  store : Nat
  temporary : Bool

private def operand? (p : CheckedProc) (head pc i : Nat) : Option Read := do
  let pc ← followJumps? p pc
  match ← p.code[pc]? with
  | .step (.object (.read val src (.reg j) _)) store _ =>
    guard (i == j)
    return ⟨.copy src,val,store,true⟩
  | .step (.borrowCell loan src (.reg j)) read _ =>
    let .step (.scalar val (.project via ⟨true,[]⟩)) endLoan _ ← p.code[← followJumps? p read]? | none
    let .step (.drop discarded) store _ ← p.code[← followJumps? p endLoan]? | none
    guard (i == j && via == loan && discarded == loan && !p.occupiedAt head loan)
    return ⟨.copy src,val,store,true⟩
  | .step (.scalar val op) store _ => return ⟨.fill (← copiedOperand? op),val,store,true⟩
  | .step (.set val a) store _ => return ⟨.fill a,val,store,true⟩
  | .step (.object (.write _ _ item _)) .. =>
    return ⟨.fill (.reg item),item,pc,false⟩
  | _ => none

private def lengthAt? (p : CheckedProc) (pc : Nat) : Option (Nat × Nat × Nat) := do
  let .step (.len i buf) next _ ← p.code[pc]? | none
  return (i,buf,next)

private def indexedOutput? (p : CheckedProc) (head i finish : Nat) (src : Read) :
    Option (ObjectOutput × Ty × ObjectShape) := do
  let .step (.object (.write view (.reg j) value shape)) next _ ← p.code[← followJumps? p src.store]? | none
  guard (j == i && src.value == value && p.occupiedAt head view)
  let .view true elem := (← p.decl.slots[view]?).ty | none
  let next ← if !src.temporary then pure next else do
    let .step (.clear discarded) advance _ ← p.code[← followJumps? p next]? | none
    guard (discarded == value)
    pure advance
  let step ← WordUpdate.read? p (← followJumps? p next)
  guard (step.slot == i && step.delta == 1 && (← followJumps? p step.yes) == head)
  return (.indexed view i finish,elem,shape)

private def appendOutput? (p : CheckedProc) (head buf : Nat) (lastIndex : Option Nat) (src : Read) :
    Option (ObjectOutput × Ty × ObjectShape) := do
  let .step (.put owner value) next _ ← p.code[← followJumps? p src.store]? | none
  guard (buf == owner && value == src.value && src.temporary &&
    (← followJumps? p next) == head && p.occupiedAt head buf)
  let .buf elem := (← p.decl.slots[buf]?).ty | none
  guard elem.isScalar
  return (.append buf lastIndex,elem,.scalar elem)

/-- Accept a whole-element load or a loop-invariant value. References
    must end before the store and temporary values must die before the latch. -/
def objectTransfer? (p : CheckedProc) (head : Nat) : Option ObjectTransfer := do
  let length := lengthAt? p head
  let test ← if let some (_,_,pc) := length then followJumps? p pc else pure head
  let .step (.cmp .lt (.reg i) limit) body finish ← p.code[test]? | none
  let body ← followJumps? p body
  -- A second read of the same length can leave a named index live on exit.
  let (index,read) ← match length,lengthAt? p body with
    | some (_,buf,_), some (j,owner,next) => do
      guard (buf == owner && limit != .reg j)
      pure (j,next)
    | _,_ => pure (i,body)
  let src ← operand? p head read index
  guard (index == i || (src.input matches .copy _) && src.value != index)
  guard (src.value != i && limit != .reg i)
  if src.temporary then guard (!p.occupiedAt head src.value && limit != .reg src.value)
  let (dst,elem,shape) ← match length with
    | some (counter,buf,_) => do
      guard (counter == i)
      appendOutput? p head buf (if index == i then none else some index) src
    | none => indexedOutput? p head i finish src
  let slots := p.decl.slots
  -- The preheader evaluates the input even on a zero-trip entry.
  match src.input with
  | .copy source =>
    guard (p.occupiedAt head source)
    let ty := (← slots[source]?).ty
    guard (ty == .slice elem || ty == .view false elem || ty == .view true elem)
  -- For indexed constant stores the native optimizer already sees the
  -- contiguous range. A separate fill guard and fallback penalize small
  -- ranges. With put we also remove the length update on each iteration.
  | .fill (.lit _) => guard length.isSome
  | .fill (.reg item) => guard (item != i && p.occupiedAt head item && (← slots[item]?).ty == elem)
  if plain : shape.bytePlain then return ⟨src.input,dst,limit,elem,shape,plain⟩
  else none

end Vive.Core.Loops.Ordered
