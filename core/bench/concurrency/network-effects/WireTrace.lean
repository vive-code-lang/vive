import Vive.Values.Reference.FiniteWorker
import Vive.Values.FiniteWorker.Captures
import Vive.Values.Syntax
import Vive.Values.KeyLower
import Vive.Values.Parallel
import Vive.Deadlock.Effects

/-! Exercise the finite-worker API on the two-queue client in this directory. -/
open Vive.Values Vive.Values.FiniteWorker Vive.Deadlock

private inductive Event where
  | send | receive | closeSender | closeReceiver
  deriving DecidableEq

private def ownedChannel (origin : String) (q : CheckedProc) : Option Event := do
  guard (q.decl.origin == origin)
  match ← q.decl.foreignSymbol with
  | "vv_owned_channel_send" => some .send
  | "vv_owned_channel_receive" => some .receive
  | "vv_owned_channel_end_send" => some .closeSender
  | "vv_owned_channel_end_receive" => some .closeReceiver
  | _ => none

private def letter : Event → Char
  | .send => 'S'
  | .receive => 'R'
  | .closeSender => 'T'
  | .closeReceiver => 'X'

private def worker (p : Checked) (origin : String) (arm : Parallel.Arm) : IO (Option (List Event)) := do
  let some q := p.findProc? arm.name | throw <| IO.userError s!"missing worker {arm.name}"
  let word := FiniteWorker.infer p (ownedChannel origin) 128 q
  let printed := word.map fun xs => String.mk (xs.map letter)
  IO.println s!"worker {arm.name} {printed.getD "inconclusive"}"
  return word

private def site (p : Checked) : IO (CheckedProc × Parallel.Site) := do
  let some root := p.findProc? "net" | throw <| IO.userError "missing net"
  let [gate] := Parallel.gates root | throw <| IO.userError "expected one dispatch"
  return (root, ← IO.ofExcept <| Parallel.site root gate)

-- The only incoming edge at each site must be the preceding call's success.
-- Thus every arrival at this dispatch has executed the two actual opens.
private def fromSuccess (q : CheckedProc) (pc : Nat) := (q.code.toList.zipIdx).all fun (ins, i) =>
  match ins with
  | .jump dest => dest != pc
  | .step _ yes no => (yes != pc || i+1 == pc) && no != pc
  | _ => true

private def opens (p : Checked) (q : CheckedProc) (gate : Nat) (sessionOrigin : String) :
    IO ((Nat × Nat) × (Nat × Nat)) := do
  let some decl := p.findProc? "session_open" | throw <| IO.userError "missing session_open"
  unless decl.decl.origin == sessionOrigin do throw <| IO.userError "unknown open provider"
  unless gate ≥ 2 && fromSuccess q gate && fromSuccess q (gate-1) do
    throw <| IO.userError "expected two consecutive opens on every path to dispatch"
  let openPair := fun (pc : Nat) => do
    let .step (.call "session_open" _ [tx,rx] []) yes _ ← q.code[pc]? | none
    guard (yes == pc+1)
    return (tx,rx)
  let some one := openPair (gate-2) | throw <| IO.userError "missing first open"
  let some two := openPair (gate-1) | throw <| IO.userError "missing second open"
  unless [one.1,one.2,two.1,two.2].eraseDups.length == 4 do
    throw <| IO.userError "expected four distinct endpoint slots"
  return (one,two)

private def channels (arm : Parallel.Arm) (first second : Nat × Nat) : IO (Fin 2 × Fin 2) := do
  let tx :: rx :: _ := arm.slots | throw <| IO.userError "missing endpoint slots"
  let owner := fun (slot a b : Nat) => if slot = a then some (0 : Fin 2)
    else if slot = b then some 1 else none
  let some send := owner tx first.1 second.1 | throw <| IO.userError "unknown sender"
  let some recv := owner rx first.2 second.2 | throw <| IO.userError "unknown receiver"
  return (send,recv)

private def actions (ports : Fin 2 × Fin 2) (word : List Event) : IO (List (Action 2)) := do
  let .closeReceiver :: .closeSender :: reverse := word.reverse | throw <| IO.userError "missing closes"
  reverse.reverse.mapM fun e => match e with
    | .send => pure (.send ports.1 .word)
    | .receive => pure (.recv ports.2 .word)
    | _ => throw <| IO.userError "early close"

private def declaredIn (p : Checked) (origin name : String) : Bool :=
  (p.records.find? (·.name == name)).any (·.origin == origin)

private def wordProtocol (p : Checked) (owned : String) : Nat → Ty → Bool
  | _+1, .named "WireEnd" [] => declaredIn p owned "WireEnd"
  | n+1, .named "WireStep" [_, .word, tail] =>
    declaredIn p owned "WireStep" && wordProtocol p owned n tail
  | _, _ => false

private def portType (p : Checked) (owned kind : String) : Ty → Bool
  | .named name [tail] => name == kind && declaredIn p owned name && wordProtocol p owned 128 tail
  | _ => false

private def capturesFit (p : Checked) (owned session : String) (arm : Parallel.Arm) : Bool :=
  (p.findProc? arm.name).any fun q =>
    let message := fun (r : Record) => r.origin == session && r.name == "SessionMessage"
    Captures.twoPorts (portType p owned "WireSender") (portType p owned "WireReceiver")
      (Captures.contents p.records message) 128 q.decl.args

def main (args : List String) : IO Unit := do
  let owned :: session :: paths := args | throw <| IO.userError "expected owned_channel.vive, buffer_session.vive and clients"
  for path in paths do
    IO.println path
    let src ← IO.ofExcept <| parseForCheck (← readInput path).texts
    let raw ← IO.ofExcept <| check src
    let lower ← IO.ofExcept <| prepareSourceLowering src
    let p ← IO.ofExcept <| lower "net"
    let (q, before) ← site raw
    let (_, after) ← site p
    unless before.gate == after.gate && before.left.slots == after.left.slots && before.right.slots == after.right.slots do
      throw <| IO.userError "dispatch captures changed during lowering"
    unless capturesFit p owned session after.left && capturesFit p owned session after.right do
      IO.println "inconclusive: worker captures do not fit two channels carrying words"
      continue
    let left ← worker p owned after.left
    let right ← worker p owned after.right
    let some a := left | continue
    let some b := right | continue
    let (first,second) ← opens raw q before.gate session
    let l ← channels after.left first second
    let r ← channels after.right first second
    unless l.1 != r.1 && l.2 != r.2 do throw <| IO.userError "channel endpoints are not unique"
    let ls ← actions l a
    let rs ← actions r b
    let sig : Effects 2 2 := ⟨fun ch => if ch = l.1 then 0 else 1, fun ch => if ch = l.2 then 0 else 1,
      fun _ => .word, fun role => if role = 0 then ls else rs⟩
    IO.println s!"sender/receiver channels {l.1.val}/{l.2.val}, {r.1.val}/{r.2.val}"
    match sig.infer with
    | none => IO.println "no completing order"
    | some order => IO.println s!"order {order.map Fin.val}, certificate {sig.certifies order}"
