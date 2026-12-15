-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.WordUpdate
import Vive.Core.Optimize.Loops.WordPath

namespace Vive.Core.Loops.Ordered

private inductive ObjectInput where
  | copy (source : Nat) (loan : Option Nat)
  | fill (value : Arg)

inductive AppendInput where
  | copy (source : Nat) (lastIndex : Option Nat)
  | fill (value : Arg)
  | singleton (source : Nat)

inductive ObjectOutput where
  | copy (view counter finish source value : Nat) (loan : Option Nat)
  | fill (view counter finish back : Nat) (item : Arg) (stage : Option Nat)
  | append (buffer : Nat) (input : AppendInput)

/-- The counter advances explicitly or with the initialized prefix of a
    buffer. A whole-object transfer needs a plain representation. -/
structure ObjectTransfer where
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
  let pc ← p.followJumps? pc
  match ← p.code[pc]? with
  | .step (.object (.read val src (.reg j) _)) store _ =>
    guard (i == j)
    return ⟨.copy src none,val,store,true⟩
  | .step (.borrowCell loan src (.reg j)) read _ =>
    let .step (.scalar val (.project via ⟨true,[]⟩)) endLoan _ ← p.code[← p.followJumps? read]? | none
    let .step (.drop discarded) store _ ← p.code[← p.followJumps? endLoan]? | none
    guard (i == j && via == loan && discarded == loan && !p.occupiedAt head loan)
    return ⟨.copy src (some loan),val,store,true⟩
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
  let .step (.object (.write view (.reg j) value shape)) next _ ← p.code[← p.followJumps? src.store]? | none
  guard (j == i && src.value == value && p.occupiedAt head view)
  let .view true elem := (← p.decl.slots[view]?).ty | none
  let next ← if !src.temporary then pure next else do
    let .step (.clear discarded) advance _ ← p.code[← p.followJumps? next]? | none
    guard (discarded == value)
    pure advance
  let step ← WordUpdate.read? p (← p.followJumps? next)
  guard (step.slot == i && step.delta == 1 && (← p.followJumps? step.yes) == head)
  let dst := match src.input with
    | .copy source loan => ObjectOutput.copy view i finish source src.value loan
    | .fill item => .fill view i finish step.yes item (if src.temporary then some src.value else none)
  return (dst,elem,shape)

private def appendElement? (p : CheckedProc) (head buf owner next : Nat) : Option Ty := do
  guard (buf == owner && (← p.followJumps? next) == head && p.occupiedAt head buf)
  let .buf elem := (← p.decl.slots[buf]?).ty | none
  guard elem.isScalar
  return elem

private def appendOutput? (p : CheckedProc) (head buf : Nat) (lastIndex : Option Nat) (src : Read) :
    Option (ObjectOutput × Ty × ObjectShape) := do
  let .step (.put owner value) next _ ← p.code[← p.followJumps? src.store]? | none
  guard (value == src.value && src.temporary)
  let elem ← appendElement? p head buf owner next
  let input := match src.input with
    | .copy source _ => AppendInput.copy source lastIndex
    | .fill value => .fill value
  return (.append buf input,elem,.scalar elem)

private def transfer? (dst : ObjectOutput) (limit : Arg) (elem : Ty) (shape : ObjectShape) :
    Option ObjectTransfer :=
  if plain : shape.bytePlain then some ⟨dst,limit,elem,shape,plain⟩ else none

/-- Accept a whole-element load or a loop-invariant value. References
    must end before the store and temporary values must die before the latch. -/
def objectTransfer? (p : CheckedProc) (head : Nat) : Option ObjectTransfer := do
  let length := lengthAt? p head
  let test ← if let some (_,_,pc) := length then p.followJumps? pc else pure head
  let .step (.cmp .lt (.reg i) limit) body finish ← p.code[test]? | none
  let body ← p.followJumps? body
  guard (limit != .reg i)
  if let some (counter,buf,_) := length then
    guard (counter == i)
    if let some (.step (.appendSlice owner source) next _) := p.code[body]? then
      let elem ← appendElement? p head buf owner next
      guard (p.occupiedAt head source && (← p.decl.slots[source]?).ty == .slice elem)
      return ← transfer? (.append buf (.singleton source)) limit elem (.scalar elem)
  -- A second read of the same length can leave a named index live on exit.
  let (index,read) ← match length,lengthAt? p body with
    | some (_,buf,_), some (j,owner,next) => do
      guard (buf == owner && limit != .reg j)
      pure (j,next)
    | _,_ => pure (i,body)
  let src ← operand? p head read index
  guard (index == i || (src.input matches .copy ..) && src.value != index)
  guard (src.value != i)
  if src.temporary then guard (!p.occupiedAt head src.value && limit != .reg src.value)
  let (dst,elem,shape) ← match length with
    | some (_,buf,_) => appendOutput? p head buf (if index == i then none else some index) src
    | none => indexedOutput? p head i finish src
  let slots := p.decl.slots
  -- The source must be available at the loop header.
  match src.input with
  | .copy source _ =>
    guard (p.occupiedAt head source)
    let ty := (← slots[source]?).ty
    guard (ty == .slice elem || ty == .view false elem || ty == .view true elem)
  | .fill (.lit _) => pure ()
  | .fill (.reg item) => guard (item != i && p.occupiedAt head item && (← slots[item]?).ty == elem)
  transfer? dst limit elem shape

end Vive.Core.Loops.Ordered
