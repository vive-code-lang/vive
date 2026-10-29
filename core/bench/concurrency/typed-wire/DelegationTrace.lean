-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Delegation

open OwnedChannel OwnedChannel.Delegation

private def label : Op → Char
  | .courier .send => 'A' | .courier .closeSender => 'B'
  | .data .send => 'C' | .data .closeSender => 'D'
  | .courier .receive => 'a' | .courier .closeReceiver => 'b'
  | .data .receive => 'c' | .data .closeReceiver => 'd'

private abbrev State := Frame Unit Unit

private def next (s : State) : List (Char × State) :=
  [Role.sender, .receiver].filterMap fun who => do
    let op ← (match who with | .sender => s.sends | .receiver => s.receives).head?
    let after ← fire s who
    return (label op, after)

private def orders (s : State) : Nat → List String
  | 0 => if s = terminal () () then [""] else []
  | n+1 => (next s).flatMap fun (label, after) =>
    (orders after n).map fun tail => String.singleton label ++ tail

private def accepted (s : State) : List Char → Bool
  | [] => decide (s = terminal () ())
  | c::cs => (next s).any fun (label, after) => c == label && accepted after cs

def main (args : List String) : IO Unit := do
  match args with
  | [] => for history in orders (initial () ()) 8 do IO.println history
  | [file] =>
    let rows := (← IO.FS.readFile file).splitOn "\n" |>.filter (· != "")
    for row in rows do
      unless accepted (initial () ()) row.toList do
        throw <| IO.userError s!"unreachable provider history: {row}"
    IO.println s!"accepted {rows.length} complete provider histories"
  | _ => throw <| IO.userError "Trace.lean [history-file]"
