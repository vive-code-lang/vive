-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Helpers
import Vive.Core.Optimize.Loops.Info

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

private def follow (p : CheckedProc) (pc : Nat) : Option Nat := Id.run do
  let mut next := pc
  for _ in [:p.code.size] do
    if let .jump i := p.code[next]! then next := i else return some next
  return none

private def increment (p : CheckedProc) (start : Nat) (home : Nat) (amount : Arg) : Option Nat := do
  let .step (.bin .add dst x y) next _ := p.code[← follow p start]! | none
  guard (dst == home && ((x == .reg home && y == amount) || (y == .reg home && x == amount)))
  follow p next

private def bound (inputs : Nat → Nat) (terms : Array Nat) : Value → Nat
  | .literal n => n.toNat | .input i => inputs i | .term k => terms[k]!

private def literal? : Value → Option UInt64
  | .literal n => some n | _ => none

private def bounds (b : Body) (inputs : Nat → Nat) : Array Nat := Id.run do
  let mut result := #[]
  for node in b.terms do
    let cap := bound inputs result
    let n := match node with
      | .read s => s.layout.maxValue.toNat
      | .binary op x y => StoredWord.binaryUpper op (literal? x) (literal? y) (cap x) (cap y)
      | .select _ x y => max (cap x) (cap y)
      | _ => StoredWord.wordMax
    result := result.push n
  return result

private def proved (cap : Value → Nat) (t : Test) : Bool := Id.run do
  if let some b := t.constant? then return b
  let low := fun x => ((literal? x).map UInt64.toNat).getD 0
  return match t.cmp,t.takeTrue with
  | .le,true | .lt,false => if t.takeTrue then cap t.left ≤ low t.right else cap t.right ≤ low t.left
  | .lt,true | .le,false => if t.takeTrue then cap t.left < low t.right else cap t.right < low t.left
  | .eq,true => false
  | .eq,false => cap t.left < low t.right || cap t.right < low t.left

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
      let bits := if size < 256 then 8 else if size < 65536 then 16 else if size < 2^32 then 32 else 64
      guard (b.terms.all fun
        | .read _ | .select .. => true
        | .binary op _ rhs => match op with
          | .add | .sub | .mul | .band | .bor | .xor => true
          | .shr | .shl => (literal? rhs).any fun n => n.toNat % 64 < bits
          | _ => false
        | _ => false)
      return bits
    limits := if step == carries.size then limits.map fun _ => StoredWord.wordMax else next
  none

/-- A skipped source region may only leave dead scalar temporaries. The
    exit can publish untouched inputs or assign new scalar outputs. -/
private def unusedAtExit (p : CheckedProc) (start : Nat) (modified : List Nat) : Bool := Id.run do
  let mut stale := modified
  let mut pc := start
  for _ in [:p.code.size] do
    match p.code[pc]! with
    | .jump next => pc := next
    | .ret ok => return p.decl.args.zipIdx.all fun (s,i) => !stale.contains i || !p.decl.liveOnExit ok s
    | .step (.set i x) next _ =>
      if let .reg src := x then if stale.contains src then return false
      stale := stale.filter (· != i)
      pc := next
    | _ => return false
  return false

private structure Nest where
  channel : Nat
  stride : Arg
  index : Nat
  stop : Arg
  test : Nat
  finish : Nat

private def geometry (p : CheckedProc) (outer inner : Region) : Option Nest := do
  let #[latch] := outer.latches | none
  let .step (.cmp .lt (.reg channel) stride) first finish := p.code[latch]! | none
  let start ← follow p first
  guard (start == outer.header && !outer.contains finish)
  let (test,idx,stop,step,next) ← inner.members.findSome? fun pc => match p.code[pc]! with
    | .step (.cmp .lt (.reg i) stop) step next =>
      if inner.contains step && !inner.contains next then some (pc,i,stop,step,next) else none
    | _ => none
  let back ← increment p step idx stride
  let outerBack ← increment p next channel (.lit 1)
  guard (idx != channel && back == inner.header && outerBack == latch)
  return ⟨channel,stride,idx,stop,test,finish⟩

private def initializers (p : CheckedProc) (outer inner : Region) (nest : Nest) :
    Option (List (Nat × UInt64)) := do
  let mut seeds : List (Nat × UInt64) := []
  let mut entered := false
  let mut pc := outer.header
  for _ in [:outer.members.size] do
    if pc == inner.header then break
    let .step (.set d x) to_ _ := p.code[pc]! | none
    guard (d != nest.channel && (seeds.lookup d).isNone)
    if d == nest.index then
      guard (!entered && x == .reg nest.channel)
      entered := true
    else
      let .lit n := x | none
      seeds := (d,n) :: seeds
    pc ← follow p to_
  guard (entered && pc == inner.header)
  return seeds

private def inputFrame (slots : Array Slot) : Array (Option Value) :=
  slots.mapIdx fun i s => if s.ty == .word then some (.input i) else none

private def point (effects : EffectPlan) (p : CheckedProc) (inner : Region) (nest : Nest) : Option Lap := do
  let slots := p.decl.slots.toArray
  let views := slots.mapIdx fun i s => if s.ty.isByteView then some i else none
  let mut lap : Lap := ⟨{},inputFrame slots,views,#[nest.index],64+4*inner.members.size⟩
  let mut pc := inner.header
  for _ in [:inner.members.size] do
    if pc == nest.test then break
    let .step op yes _ := p.code[pc]! | none
    lap ← match op with
      | .call name [] args [] => Lanes.Helpers.expand effects name lap args
      | .byteLoad .. | .byteStore .. | .set .. | .bin .. | .select .. | .drop .. | .clear .. | .move .. =>
        lap.primitive (fun i => slots[i]!.ty) op
      | _ => none
    pc ← follow p yes
  guard (pc == nest.test && !lap.body.readsAfterStore)
  return lap

private def states (p : CheckedProc) (nest : Nest) (lap : Lap) (seeds : List (Nat × UInt64)) :
    Option (Array Carry) := do
  let initial := inputFrame p.decl.slots.toArray
  let (dst,stored) ← lap.body.store
  let spans := dst :: lap.body.reads.toList
  guard (spans.all fun s => s.unitByte && s.cursor == nest.index && s.offset == 0)
  let unchanged := fun (i : Nat) => lap.frame[i]! == initial[i]!
  let coordinate := fun i => i == nest.channel || i == nest.index
  let fixed : Arg → Bool := fun | .lit _ => true | .reg i => unchanged i && !coordinate i && (seeds.lookup i).isNone
  guard (fixed nest.stop && fixed nest.stride && unchanged nest.index && unchanged nest.channel)
  let values := lap.body.terms.toList.flatMap Term.operands ++
    (lap.body.tests.toList.flatMap fun t => [t.left,t.right]) ++ [stored]
  let mut carries := #[]
  let mut modified := [nest.index,nest.channel] ++ seeds.map Prod.fst
  for i in [:initial.size] do
    unless unchanged i do modified := i :: modified
    if values.contains (.input i) then
      guard (!coordinate i)
      if let some seed := seeds.lookup i then
        let out ← lap.frame[i]!
        carries := carries.push ⟨i,seed,out⟩
      else guard (unchanged i)
  guard (!carries.isEmpty && unusedAtExit p nest.finish modified)
  return carries

private def project (effects : EffectPlan) (p : CheckedProc) (outer inner : Region) : Option Plan := do
  let nest ← geometry p outer inner
  let seeds ← initializers p outer inner nest
  let lap ← point effects p inner nest
  let carries ← states p nest lap seeds
  let bits ← width? lap.body carries
  return ⟨outer,nest.finish,nest.channel,nest.stride,nest.stop,lap.body,carries,bits,64+4*inner.members.size-lap.mapperSteps⟩

def select (effects : EffectPlan) (p : CheckedProc) (info : Info p) : Array Plan := Id.run do
  let mut plans := #[]
  for outer in info.regions do
    let #[child] := outer.children | continue
    let some inner := info.regions.find? (·.header == child) | continue
    unless inner.children.isEmpty do continue
    if let some plan := project effects p outer inner then plans := plans.push plan
  return plans

end Vive.Core.Loops.Channels
