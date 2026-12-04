-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.WordUpdate
import Vive.Core.Optimize.Loops.WordPath

namespace Vive.Core.Loops.Ordered

inductive ObjectInput where
  | copy (source : Nat)
  | fill (value : Nat)

/-- The counter is the only live value changed by a completed lap. A whole
    object store can write all of its bytes only for a plain representation. -/
structure ObjectTransfer where
  input : ObjectInput
  destination : Nat
  index : Nat
  limit : Arg
  finish : Nat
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
  | .step (.scalar val (.copy item)) store _ =>
    return ⟨.fill item,val,store,true⟩
  | .step (.object (.write _ _ item _)) .. =>
    return ⟨.fill item,item,pc,false⟩
  | _ => none

/-- Accept a whole-element load or a loop-invariant value. References
    must end before the store and temporary values must die before the latch. -/
def objectTransfer? (p : CheckedProc) (head : Nat) : Option ObjectTransfer := do
  let .step (.cmp .lt (.reg i) limit) body finish ← p.code[head]? | none
  let src ← operand? p head body i
  let .step (.object (.write dst (.reg j) value shape)) next _ ← p.code[← followJumps? p src.store]? | none
  guard (j == i && src.value == value && value != i && limit != .reg i)
  let next ← if !src.temporary then pure next else do
    let .step (.clear discarded) advance _ ← p.code[← followJumps? p next]? | none
    guard (discarded == value && !p.occupiedAt head value && limit != .reg value)
    pure advance
  let step ← WordUpdate.read? p (← followJumps? p next)
  let back ← followJumps? p step.yes
  guard (step.slot == i && step.delta == 1 && back == head)
  let slots := p.decl.slots
  -- The preheader evaluates the descriptors even on a zero-trip entry.
  guard (p.occupiedAt head dst)
  let .view true elem := (← slots[dst]?).ty | none
  match src.input with
  | .copy source =>
    guard (p.occupiedAt head source)
    let ty := (← slots[source]?).ty
    guard (ty == .slice elem || ty == .view false elem || ty == .view true elem)
  | .fill item => guard (item != i && p.occupiedAt head item && (← slots[item]?).ty == elem)
  if plain : shape.bytePlain then return ⟨src.input,dst,i,limit,finish,shape,plain⟩
  else none

end Vive.Core.Loops.Ordered
