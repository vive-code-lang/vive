-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Ordered.Body
import Vive.Core.Optimize.Loops.Ordered.Guards
import Vive.Core.Optimize.Loops.Summary
import Vive.Core.Optimize.Loops.Backing.Descriptor
import Vive.Core.Optimize.Loops.WordPath

namespace Vive.Core.Loops.Ordered

private inductive Origin where
  | entry (arg : Arg) | loaded (pc : Nat) | computed (pc : Nat) | vacant
  deriving BEq, Inhabited

private inductive Store where
  | view (pc : Nat) (layout : ByteLayout) (offset value : Origin)
  | append (buffer : Nat) (value : Origin)

private structure Lap where
  writes : Std.HashMap Nat Origin := {}
  live : Std.HashSet Nat := {}
  read : Option (Nat × ByteLayout) := none
  store : Option Store := none

private def Lap.uses (lap : Lap) (args : List Arg) : Lap := Id.run do
  let mut live := lap.live
  for a in args do
    if let .reg i := a then unless lap.writes.contains i do live := live.insert i
  return {lap with live}

private def Lap.value (lap : Lap) : Arg → Origin
  | .reg i => lap.writes.getD i (.entry (.reg i))
  | a => .entry a

private def Lap.write (lap : Lap) (dst : Nat) (value : Origin) : Lap :=
  {lap with writes := lap.writes.insert dst value}

private def Lap.cast (s : Lap) (d : Nat) (a : Arg) (src : IntRep) (dst : IntDomain) : Option Lap := do
  let some (pc,layout) := s.read | none
  guard (s.value a == .loaded pc && preservesLoad layout src dst)
  return (s.uses [a]).write d (.loaded pc)

private def Lap.step (s : Lap) (slots : Array Slot) (pc : Nat) : Op → Option Lap
  | .set d a => some ((s.uses [a]).write d (s.value a))
  | .bin _ d a b => some ((s.uses [a,b]).write d (.computed pc))
  | .byteLoad d _ i layout | .octetLoad d _ i layout => do
    guard (s.read.isNone && s.store.isNone)
    return {(s.uses [i]).write d (.loaded pc) with read := some (pc,layout)}
  | .scalar d (.integer ⟨.cast,src,dst⟩ a _)
  | .scalar d (.integer ⟨.bits,src,dst⟩ a _) => s.cast d a src dst
  | .scalar d (.octetOfWord a) => s.cast d a IntDomain.word.rep .octet
  | .scalar d (.wordOfOctet i) => s.cast d (.reg i) IntDomain.octet.rep .word
  | .scalar d op => do
    let a ← copiedOperand? op
    guard slots[d]!.ty.isScalar
    return (s.uses [a]).write d (s.value a)
  | .drop d | .clear d => do
    guard slots[d]!.ty.isScalar
    return (s.uses [.reg d]).write d .vacant
  | .byteStore _ i a layout => do
    guard s.store.isNone
    return {s.uses [i,a] with store := some (.view pc layout (s.value i) (s.value a))}
  | .put buf elem => do
    guard (s.store.isNone && slots[buf]!.ty == .buf .octet)
    let value := s.value (.reg elem)
    return {(s.uses [.reg elem]).write elem .vacant with store := some (.append buf value)}
  | _ => none

/-- A literal made from repetitions of one byte has the same encoding in either order. -/
private def fillByte? (layout : ByteLayout) (source : Arg) : Option Arg := do
  if layout == .u8 then return source
  let .lit n := source | none
  let byte := n % 256
  guard (n == layout.maxValue / 255 * byte)
  return .lit byte

def bulk? (p : CheckedProc) (r : Region) (f : Facts p) (trip : Trip) (spans : Array Span)
    (arithmetic : Arithmetic.Plan := {}) : Option Bulk := do
  guard (!trip.postTest && trip.test == r.header && spans.size ≤ 2)
  let slots := p.decl.slots.toArray
  let mut lap := ({} : Lap).uses [.reg trip.counter,trip.limit]
  let mut pc := trip.body
  for _ in [:r.size] do
    if pc == r.header then break
    guard (r.contains pc)
    match p.code[pc]! with
    | .jump dst => pc := dst
    | .step (.cmp .eq a (.lit 0)) yes _ =>
      let .computed hi := lap.value a | none
      guard (arithmetic.highZero hi)
      pc := yes
    | .step (.cmp .le a b) yes _ =>
      guard (arithmetic.facts.contains pc)
      lap := lap.uses [a,b]
      pc := yes
    | .step op yes _ => lap ← lap.step slots pc op; pc := yes
    | _ => none
  guard (pc == r.header)
  let occupied := p.occupiedAt r.header
  guard (lap.live.toList.all occupied)
  let (destination,layout,step,address,value) ← match ← lap.store with
    | .view store layout address value => do
      let span ← spans.find? (·.pc == store)
      guard (span.step.natAbs == layout.bytes)
      pure (Destination.view span,layout,span.step,address,value)
    | .append buf value => do
      guard (occupied buf)
      pure (Destination.append buf,ByteLayout.u8,(1 : Int),Origin.vacant,value)
  let transfer : Transfer ← match lap.read,value with
    | some (read,input),.loaded use => do
      let source ← spans.find? (·.pc == read)
      guard (read == use && input == layout && source.step == step)
      pure (.copy source)
    | none,.entry a => do
      guard (lap.value a == .entry a)
      if let .reg home := a then
        guard (occupied home && (p.graph.valueAt? r.header home).isSome)
      if let some byte := fillByte? layout a then pure (.fill (.byte byte))
      else if FillInput.patternBytes % layout.bytes == 0 then pure (.fill (.field layout a))
      else none
    | _,_ => none
  let mut advances := []
  for home in lap.live.toList.mergeSort do
    if lap.value (.reg home) != .entry (.reg home) then
      let induction ← f.recurrences.find? (·.home == home)
      advances := (home,induction.step) :: advances
  let rest := lap.writes.keys.filter fun home => lap.writes[home]! != .vacant && !lap.live.contains home
  -- Only private scalar homes can be reconstructed after the last store.
  -- A write through an argument belongs in the final ordered iteration.
  let firstLocal := p.decl.args.length
  let localWord := fun i => i ≥ firstLocal && slots[i]!.ty == .word
  let zero := fun i => match lap.writes[i]! with | .computed hi => arithmetic.highZero hi | _ => false
  let offset := fun i => localWord i && (lap.writes[i]! == address || zero i)
  let remainder :=
    if rest.isEmpty then Remainder.done
    else if (transfer matches .fill _) && layout != .u8 && rest.all offset then
      let (zeros,offsets) := rest.partition zero
      .lastOffset offsets zeros
    else if transfer matches .copy _ then
      if rest.all (fun i => i ≥ firstLocal && lap.writes[i]! == value) then .copied layout rest
      -- A copy can compute two different offsets. Neither escapes a return in a local word.
      else if (p.code[trip.exit]! matches .ret true) && rest.all localWord then .done
      else .lastLap
    else .lastLap
  return ⟨transfer,destination,advances,remainder,false⟩

def Bulk.withBackings (b : Bulk) (origins : Backings p) (header : Nat) : Bulk := Id.run do
  let some (src,dst) := b.appendPair? | return b
  let some source := origins.at? header src | return b
  let some dest := origins.at? header dst | return b
  let .allocation birth := dest.root | return b
  let disjoint := match source.root with
    | .formal _ | .literal _ | .linked _ => true
    | .allocation other => birth != other
    | .local _ => false
  return {b with disjoint}

end Vive.Core.Loops.Ordered
