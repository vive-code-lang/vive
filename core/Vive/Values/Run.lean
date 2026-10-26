import Vive.Values.IR

/-! Reference execution for checked value procedures. Unlike native code, the
    model keeps a vacant slot explicit and never stores an uninitialized element. -/
namespace Vive.Values

/-- Reference allocator policy. maxElements bounds all live owner words plus
    buffer capacity. Attempt zero is the first nonempty allocation or growth.
    A denied operation takes its normal failure edge. -/
structure RunPolicy where
  maxElements : Nat := 1048576
  denyAttempt : Option Nat := none

structure RunReport where
  ok : Bool
  word : Option UInt64
  allocationsAttempted : Nat
  ownersCreated : Nat
  ownersReleased : Array Nat
  elementsHeld : Nat
  deriving Repr

private inductive Value where
  | word (n : UInt64)
  | owner (id : Nat) (cells : Array UInt64)
  | record (fields : List Value)
  | buffer (capacity : Nat) (live : Array Value)
  deriving Inhabited

private abbrev Slots := Array (Option Value)

private def liveAt (slots : Slots) (i : Nat) : Result Value :=
  (slots[i]?.join).elim (.error s!"reference: vacant slot {i}") .ok

private def readArg (slots : Slots) : Arg → Result UInt64
  | .lit n => pure n
  | .reg i => do
    let .word n ← liveAt slots i | throw "reference: expected word"
    return n

private def readBuffer (slots : Slots) (i : Nat) : Result (Nat × Array Value) := do
  let .buffer cap live ← liveAt slots i | throw "reference: expected buffer"
  return (cap, live)

private structure Memory where
  attempts : Nat := 0
  owners : Nat := 0
  released : Array Nat := #[]
  held : Nat := 0

private def request (policy : RunPolicy) (mem : Memory) (n : Nat) : Bool × Memory :=
  if n == 0 then (true, mem)
  else
    let allowed := mem.held + n ≤ policy.maxElements && policy.denyAttempt != some mem.attempts
    (allowed, { mem with attempts := mem.attempts + 1, held := if allowed then mem.held + n else mem.held })

/-- Recursive destruction mirrors the specified reverse declaration/index order
    without relying on the C layout or on raw bits left after a move. -/
private partial def release (v : Value) (mem : Memory) : Memory :=
  match v with
  | .word _ => mem
  | .owner id cells => { mem with held := mem.held - cells.size, released := mem.released.push id }
  | .record fields => fields.foldr release mem
  | .buffer cap elems => elems.foldr release { mem with held := mem.held - cap }

private def runBin (f : Bin) (a b : UInt64) : UInt64 := match f with
  | .add => a + b | .sub => a - b | .mul => a * b
  | .xor => a ^^^ b | .shr => a >>> (b % 64)

private def runCmp (f : Cmp) (a b : UInt64) : Bool := match f with
  | .eq => a == b | .lt => a < b | .le => a ≤ b

private structure Effect where
  ok : Bool
  slots : Slots
  mem : Memory

private def runOp (policy : RunPolicy) (slots : Slots) (mem : Memory) : Op → Result Effect
  | .set dst a => do return ⟨true, slots.set! dst (.some (.word (← readArg slots a))), mem⟩
  | .bin fn dst a b => do
    let v := runBin fn (← readArg slots a) (← readArg slots b)
    return ⟨true, slots.set! dst (.some (.word v)), mem⟩
  | .cmp fn a b => do return ⟨runCmp fn (← readArg slots a) (← readArg slots b), slots, mem⟩
  | .move src dst => do
    let v ← liveAt slots src
    return ⟨true, (slots.set! src none).set! dst v, mem⟩
  | .drop i => do
    let v ← liveAt slots i
    return ⟨true, slots.set! i none, release v mem⟩
  | .pack dst fields => do
    let vs ← fields.mapM (liveAt slots)
    let moved := fields.foldl (fun s i => s.set! i none) slots
    return ⟨true, moved.set! dst (.some (.record vs)), mem⟩
  | .unpack src fields => do
    let .record vs ← liveAt slots src | throw "reference: expected record"
    let moved := (fields.zip vs).foldl (fun (s : Slots) (i,v) => s.set! i v) (slots.set! src none)
    return ⟨true, moved, mem⟩
  | .alloc dst size => do
    let n := (← readArg slots size).toNat
    let (allowed, mem) := request policy mem n
    if !allowed then return ⟨false, slots, mem⟩
    let v := Value.owner mem.owners (Array.replicate n 0)
    return ⟨true, slots.set! dst v, { mem with owners := mem.owners + 1 }⟩
  | .store owner index val => do
    let .owner id cells ← liveAt slots owner | throw "reference: expected owner"
    let i := (← readArg slots index).toNat
    let v ← readArg slots val
    if i ≥ cells.size then return ⟨false, slots, mem⟩
    return ⟨true, slots.set! owner (.some (.owner id (cells.set! i v))), mem⟩
  | .load dst owner index => do
    let .owner _ cells ← liveAt slots owner | throw "reference: expected owner"
    let i := (← readArg slots index).toNat
    let some v := cells[i]? | return ⟨false, slots, mem⟩
    return ⟨true, slots.set! dst (.some (.word v)), mem⟩
  | .init dst capacity => do
    let n := (← readArg slots capacity).toNat
    let (allowed, mem) := request policy mem n
    if !allowed then return ⟨false, slots, mem⟩
    return ⟨true, slots.set! dst (.some (.buffer n #[])), mem⟩
  | .reserve buf capacity => do
    let (old, live) ← readBuffer slots buf
    let n := (← readArg slots capacity).toNat
    if n ≤ old then return ⟨true, slots, mem⟩
    let (allowed, mem) := request policy mem (n - old)
    if !allowed then return ⟨false, slots, mem⟩
    return ⟨true, slots.set! buf (.some (.buffer n live)), mem⟩
  | .len dst buf => do
    let (_, live) ← readBuffer slots buf
    return ⟨true, slots.set! dst (.some (.word live.size.toUInt64)), mem⟩
  | .capacity dst buf => do
    let (cap, _) ← readBuffer slots buf
    return ⟨true, slots.set! dst (.some (.word cap.toUInt64)), mem⟩
  | .put buf elem => do
    let (cap, live) ← readBuffer slots buf
    if live.size ≥ cap then return ⟨false, slots, mem⟩
    let v ← liveAt slots elem
    return ⟨true, (slots.set! elem none).set! buf (.some (.buffer cap (live.push v))), mem⟩
  | .take buf elem => do
    let (cap, live) ← readBuffer slots buf
    let some v := live.back? | return ⟨false, slots, mem⟩
    return ⟨true, (slots.set! buf (.some (.buffer cap live.pop))).set! elem v, mem⟩
  | .call .. => throw "reference: call requires a continuation"

private structure Frame where
  proc : CheckedProc
  pc : Nat
  slots : Slots

private structure Continuation where
  caller : Frame
  args : List Nat
  yes : Nat
  no : Nat

private def findProc (p : Checked) (name : String) : Result CheckedProc :=
  (p.procs.find? (·.decl.name == name)).elim (.error s!"unknown value procedure '{name}'") .ok

private def frame (p : CheckedProc) (args : Slots) : Frame :=
  ⟨p, 0, args ++ Array.replicate p.decl.locals.length none⟩

/-- A single instruction budget covers all calls and backwards jumps. A call
    moves its actual slots into the callee, then restores their exit state on
    either edge; slots outside that argument list stay in the caller. -/
private def exec (p : Checked) (policy : RunPolicy) :
    Nat → Frame → List Continuation → Memory → Result (Bool × Slots × Memory)
  | 0, _, _, _ => throw "value execution exhausted its instruction fuel"
  | fuel+1, f, stack, mem => do
    let some instr := f.proc.code[f.pc]? | throw s!"reference: missing instruction at {f.pc}"
    match instr with
    | .ret ok =>
      match stack with
      | [] => return (ok, f.slots, mem)
      | k :: rest =>
        let slots := k.args.zipIdx.foldl (fun (s : Slots) (i,j) => s.set! i f.slots[j]!) k.caller.slots
        exec p policy fuel { k.caller with pc := if ok then k.yes else k.no, slots } rest mem
    | .jump pc => exec p policy fuel { f with pc } stack mem
    | .step (.call name _ args) yes no =>
      let callee ← findProc p name
      let values := args.map (fun i => f.slots[i]!)
      let saved := args.foldl (fun s i => s.set! i none) f.slots
      let k := Continuation.mk { f with slots := saved } args yes no
      exec p policy fuel (frame callee values.toArray) (k :: stack) mem
    | .step op yes no =>
      let e ← runOp policy f.slots mem op
      exec p policy fuel { f with pc := if e.ok then yes else no, slots := e.slots } stack e.mem

/-- Run the scalar export convention: initialized words are passed by value and
    the one initially vacant word is returned only on success. Zero-sized owners
    still have a logical identity; they do not count as allocator attempts. -/
def runWordsObserved (p : Checked) (name : String) (inputs : List UInt64)
    (fuel : Nat := 100000) (policy : RunPolicy := {}) : Result RunReport := do
  let proc ← findProc p name
  let d := proc.decl
  let result ← d.wordEntryResult
  let inputsDecl := d.args.filter (·.live)
  unless inputsDecl.length == inputs.length do throw s!"value entry expects {inputsDecl.length} word input(s)"
  let mut args := #[]
  let mut remaining := inputs
  for slot in d.args do
    if slot.live then
      args := args.push (.some (.word remaining.head!))
      remaining := remaining.tail!
    else args := args.push none
  let (ok, slots, mem) ← exec p policy fuel (frame proc args) [] {}
  let word ← if ok then some <$> readArg slots (.reg result) else pure none
  return ⟨ok, word, mem.attempts, mem.owners, mem.released, mem.held⟩

def runWords (p : Checked) (name : String) (inputs : List UInt64) (fuel : Nat := 100000) :
    Result (Bool × Option UInt64) := do
  let r ← runWordsObserved p name inputs fuel
  return (r.ok, r.word)

end Vive.Values
