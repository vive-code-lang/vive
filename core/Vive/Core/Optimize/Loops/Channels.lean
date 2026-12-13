-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Comparison
import Vive.Core.Optimize.Loops.Lanes.Helpers
import Vive.Core.Optimize.Loops.Info
import Vive.Core.Optimize.Loops.WordPath
import Vive.Core.Optimize.LiveOut
import Vive.Core.SlotTable

namespace Vive.Core.Loops.Channels

open Lanes (Value Body Term Test Lap)

structure Carry where
  home : Nat
  initial : UInt64
  next : Value
  deriving Inhabited, Repr

/-- Per-channel scalar state advances along the sample coordinate. Lanes in a
    vector have different channel coordinates, even across the next sample. -/
structure Plan where
  region : Region
  finish : Nat
  channel : Nat
  stride : Arg
  stop : Arg
  body : Body
  carried : Array Carry
  bits : Nat
  expandedInstructions : Nat

theorem independent {a b x y width : Nat} (left : a < width) (right : b < width)
    (same : x*width+a = y*width+b) : a = b := by
  have h := congrArg (· % width) same
  simpa only [Nat.add_comm (x*width),Nat.add_comm (y*width),Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt left,Nat.mod_eq_of_lt right] using h

private def increment (p : CheckedProc) (start : Nat) (home : Nat) (amount : Arg) : Option Nat := do
  let .step (.bin .add dst x y) next _ := p.code[← p.followJumps? start]! | none
  guard (dst == home && ((x == .reg home && y == amount) || (y == .reg home && x == amount)))
  p.followJumps? next

private def bound (inputs : Nat → Nat) (terms : Array Nat) : Value → Nat
  | .literal n => n.toNat | .input i => inputs i | .term k => terms[k]!

private def bounds (b : Body) (inputs : Nat → Nat) : Array Nat := Id.run do
  let mut result := #[]
  for node in b.terms do
    let cap := bound inputs result
    let n := match node with
      | .read s => s.layout.maxValue.toNat
      | .binary op x y => StoredWord.binaryUpper op x.literal? y.literal? (cap x) (cap y)
      | .select _ x y => max (cap x) (cap y)
      | _ => StoredWord.wordMax
    result := result.push n
  return result

private def proved (cap : Value → Nat) (t : Test) : Bool := Id.run do
  if let some b := t.constant? then return b
  let low := fun (x : Value) => (x.literal?.map UInt64.toNat).getD 0
  return match t.cmp.edge t.takeTrue with
  | .atMost => cap t.left ≤ low t.right
  | .atLeast => cap t.right ≤ low t.left
  | .less => cap t.left < low t.right
  | .greater => cap t.right < low t.left
  | .equal => false
  | .different => cap t.left < low t.right || cap t.right < low t.left

/-- Close the carried bounds under one scalar step. If a recurrence keeps
    growing, the word-width bound remains valid and finite to compute. -/
private def width? (b : Body) (carries : Array Carry) : Option Nat := do
  let mut limits := carries.map (·.initial.toNat)
  for step in [:carries.size+2] do
    let inputs := fun i => (carries.findIdx? (·.home == i)).elim StoredWord.wordMax (limits[·]!)
    let ts := bounds b inputs
    let cap := bound inputs ts
    let next := carries.mapIdx fun i c => max limits[i]! (cap c.next)
    if next == limits then
      guard (b.tests.all (proved cap))
      let size := max (ts.foldl max 0) (limits.foldl max 0)
      let size := b.terms.foldl (fun m n => n.operands.foldl (fun m v => max m (cap v)) m) size
      let bits := Lanes.storageBits size
      guard (b.terms.all fun
        | .read _ | .select .. => true
        | .binary op _ rhs => match op with
          | .add | .sub | .mul | .band | .bor | .xor => true
          | .shr | .shl => rhs.literal?.any fun n => n.toNat % 64 < bits
          | _ => false
        | _ => false)
      return bits
    limits := if step == carries.size then limits.map fun _ => StoredWord.wordMax else next
  none

private structure Nest where
  channel : Nat
  stride : Arg
  index : Nat
  stop : Arg
  test : Nat
  start : Nat
  finish : Nat

-- Return the edge where the index is below the bound first.
private def below? : Instr → Option (Nat × Arg × Nat × Nat)
  | .step (.cmp .lt (.reg i) bound) first finish
  | .step (.cmp .le bound (.reg i)) finish first => some (i,bound,first,finish)
  | _ => none

private def geometry (p : CheckedProc) (outer inner : Region) : Option Nest := do
  let #[latch] := outer.latches | none
  let bound := if p.code[outer.header]! matches .step (.cmp ..) .. then outer.header else latch
  let (channel,stride,first,finish) ← below? p.code[bound]!
  let start ← p.followJumps? first
  guard (!outer.contains finish && (if bound == outer.header then outer.contains start else start == outer.header))
  let (test,idx,stop,step,next) ← inner.members.findSome? fun pc => do
    let (i,stop,step,next) ← below? p.code[pc]!
    guard (inner.contains step && !inner.contains next)
    return (pc,i,stop,step,next)
  let back ← increment p step idx stride
  let outerBack ← increment p next channel (.lit 1)
  guard (idx != channel && back == inner.header && outerBack == bound)
  return ⟨channel,stride,idx,stop,test,start,finish⟩

private def initializers (p : CheckedProc) (outer inner : Region) (nest : Nest) :
    Option (List (Nat × UInt64)) := do
  let mut seeds : List (Nat × UInt64) := []
  let mut entered := false
  let mut pc := nest.start
  for _ in [:outer.size] do
    if pc == inner.header then break
    let .step (.set d x) to_ _ := p.code[pc]! | none
    guard (d != nest.channel && (seeds.lookup d).isNone)
    if d == nest.index then
      guard (!entered && x == .reg nest.channel)
      entered := true
    else
      let .lit n := x | none
      seeds := (d,n) :: seeds
    pc ← p.followJumps? to_
  guard (entered && pc == inner.header)
  return seeds

private def inputFrame (slots : Array Slot) : Array (Option Value) :=
  slots.mapIdx fun i s => if s.ty == .word then some (.input i) else none

private def point (effects : EffectPlan) (table : SlotTable p) (inner : Region) (nest : Nest)
    (initial : Array (Option Value)) : Option Lap := do
  let slots := table.val
  let views := slots.mapIdx fun i s => if inline s.ty.isByteView then some (Lanes.ViewBinding.whole i) else none
  let mut lap : Lap := {frame := initial, views, cursors := #[nest.index], mapperSteps := Lap.allowance inner.size}
  let mut pc := inner.header
  for _ in [:inner.size] do
    if pc == nest.test then break
    let .step op yes _ := p.code[pc]! | none
    lap ← match op with
      | .call name [] args [] => Lanes.Helpers.expand effects name lap args
      | .byteLoad .. | .byteStore .. | .set .. | .bin .. | .select .. | .drop .. | .clear .. | .move .. =>
        lap.primitive (fun i => slots[i]!.ty) op
      | _ => none
    pc ← p.followJumps? yes
  guard (pc == nest.test && !lap.body.readsAfterStore && lap.body.windows.isEmpty)
  return lap

/-- The entry slots that feed a term, a test or the stored sample. -/
private def inputs (body : Body) (stored : Value) : BitMask :=
  let mark := fun (seen : BitMask) (v : Value) => match v with
    | .input i => seen ||| BitMask.bit i
    | _ => seen
  let used := body.terms.foldl (fun seen term => term.operands.foldl mark seen) (mark 0 stored)
  body.tests.foldl (fun seen test => mark (mark seen test.left) test.right) used

private def states (p : CheckedProc) (nest : Nest) (initial : Array (Option Value)) (lap : Lap)
    (seeds : List (Nat × UInt64)) : Option (Array Carry) := do
  let (dst,stored) ← lap.body.singleStore?
  let spans := dst :: lap.body.reads.toList
  guard (spans.all fun s => s.unitByte && s.cursor == nest.index && s.offset == 0)
  let unchanged := fun (i : Nat) => lap.frame[i]! == initial[i]!
  let coordinate := fun i => i == nest.channel || i == nest.index
  let fixed : Arg → Bool := fun | .lit _ => true | .reg i => unchanged i && !coordinate i && (seeds.lookup i).isNone
  guard (fixed nest.stop && fixed nest.stride && unchanged nest.index && unchanged nest.channel)
  let used := inputs lap.body stored
  let mut carries := #[]
  let mut modified := [nest.index,nest.channel] ++ seeds.map Prod.fst
  for i in [:initial.size] do
    unless unchanged i do modified := i :: modified
    if used.contains i then
      guard (!coordinate i)
      if let some seed := seeds.lookup i then
        let out ← lap.frame[i]!
        carries := carries.push ⟨i,seed,out⟩
      else guard (unchanged i)
  guard (!carries.isEmpty && Optimizer.hiddenAt p nest.finish modified)
  return carries

private def project (effects : EffectPlan) (slots : Thunk (SlotTable p)) (outer inner : Region) : Option Plan := do
  let nest ← geometry p outer inner
  let seeds ← initializers p outer inner nest
  let table := slots.get
  let initial := inputFrame table.val
  let lap ← point effects table inner nest initial
  let carries ← states p nest initial lap seeds
  let bits ← width? lap.body carries
  return ⟨outer,nest.finish,nest.channel,nest.stride,nest.stop,lap.body,carries,bits,Lap.allowance inner.size-lap.mapperSteps⟩

def select (effects : EffectPlan) (slots : Thunk (SlotTable p)) (info : Info p) : Array Plan := Id.run do
  let mut plans := #[]
  for outer in info.regions do
    let #[child] := outer.children | continue
    let some inner := info.atHeader? child | continue
    unless inner.children.isEmpty do continue
    if let some plan := project effects slots outer inner then plans := plans.push plan
  return plans

end Vive.Core.Loops.Channels
