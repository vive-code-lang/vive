-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Facts
import Vive.Core.Optimize.Loops.Backing
import Vive.Core.Optimize.Loops.WordPath

namespace Vive.Core.Loops.Ordered

inductive FillInput where
  | byte (value : Arg)
  | field (layout : ByteLayout) (value : Arg)
  deriving BEq, Inhabited

def FillInput.patternBytes := 16
def FillInput.copiesPerBlock := 8
def FillInput.blockBytes := patternBytes * copiesPerBlock

inductive Transfer where
  | copy (source : Span)
  | fill (input : FillInput)
  deriving Inhabited

inductive Destination where
  | view (span : Span)
  | append (buffer : Nat)
  deriving Inhabited

def Destination.width : Destination → Nat
  | .view s => s.width
  | .append _ => 1

inductive Remainder where
  | lastLap
  | done
  | lastOffset (slots : List Nat)
  | copied (layout : ByteLayout) (slots : List Nat)
  deriving BEq, Inhabited

/-- A contiguous copy leaves its final loaded value at the last destination,
    even when overlapping ranges propagate earlier writes. -/
structure Bulk where
  transfer : Transfer
  destination : Destination
  advances : List (Nat × Int)
  remainder : Remainder
  disjoint : Bool := false
  deriving Inhabited

def Bulk.complete (b : Bulk) : Bool := !(b.remainder matches .lastLap)

private inductive Origin where
  | entry (arg : Arg) | loaded (pc : Nat) | computed (pc : Nat) | vacant
  deriving BEq, Inhabited

private inductive Store where
  | view (pc : Nat) (layout : ByteLayout) (offset value : Origin)
  | append (buffer : Nat) (value : Origin)

private structure Lap where
  values : Array Origin
  written : Std.HashSet Nat := {}
  live : Std.HashSet Nat := {}
  read : Option (Nat × ByteLayout) := none
  store : Option Store := none

private def Lap.uses (lap : Lap) (args : List Arg) : Lap := Id.run do
  let mut live := lap.live
  for a in args do
    if let .reg i := a then unless lap.written.contains i do live := live.insert i
  return {lap with live}

private def Lap.value (lap : Lap) : Arg → Origin
  | .reg i => lap.values[i]!
  | a => .entry a

private def Lap.write (lap : Lap) (dst : Nat) (value : Origin) : Lap :=
  {lap with written := lap.written.insert dst, values := lap.values.set! dst value}

/-- A load zero-extends the encoded field. Keep its identity through
    a conversion only when every possible loaded value survives. -/
def preservesLoad (layout : ByteLayout) (src : IntRep) (dst : IntDomain) : Bool :=
  let hi : Int := layout.maxValue.toNat
  hi ≤ src.upper && dst.lo ≤ 0 && hi ≤ dst.hi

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

def bulk? (p : CheckedProc) (r : Region) (f : Facts p) (trip : Trip) (spans : Array Span) :
    Option Bulk := do
  guard (!trip.postTest && trip.test == r.header && spans.size ≤ 2)
  let slots := p.decl.slots.toArray
  let mut lap : Lap := {values := (Array.range slots.size).map fun i => .entry (.reg i)}
  lap := lap.uses [.reg trip.counter,trip.limit]
  let mut pc := trip.body
  for _ in [:r.size] do
    if pc == r.header then break
    guard (r.contains pc)
    match p.code[pc]! with
    | .jump dst => pc := dst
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
    if lap.written.contains home && lap.values[home]! != .entry (.reg home) then
      let induction ← f.recurrences.find? (·.home == home)
      advances := (home,induction.step) :: advances
  let rest := lap.written.toList.filter fun home =>
    lap.values[home]! != .vacant && !lap.live.contains home
  -- Only private scalar homes can be reconstructed after the last store.
  -- A write through an argument belongs in the final ordered iteration.
  let firstLocal := p.decl.args.length
  let offset := fun i => i ≥ firstLocal && slots[i]!.ty == .word && lap.values[i]! == address
  let remainder :=
    if rest.isEmpty then Remainder.done
    else if (transfer matches .fill _) && layout != .u8 && rest.all offset then
      .lastOffset rest
    else if (transfer matches .copy _) && rest.all (fun i => i ≥ firstLocal && lap.values[i]! == value) then
      .copied layout rest
    else .lastLap
  return ⟨transfer,destination,advances,remainder,false⟩

/-- Appending uses unused capacity beyond the live extent. Only independent
    allocation origins can discharge its overlap guard statically. -/
def Bulk.appendPair? (b : Bulk) : Option (Nat × Nat) := do
  let .copy source := b.transfer | none
  let .append dest := b.destination | none
  return (source.view,dest)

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
