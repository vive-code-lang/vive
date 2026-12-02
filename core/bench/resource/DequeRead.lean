-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check
import Vive.Frontend
import Vive.Core.Reference.FrameOccupancy.Composition
import Vive.Core.Reference.DequeRead

open Vive.Core Vive.Core.Reference

private def load (supplied : Vive.Source.Texts := []) : IO (Program × Checked) := do
  let source ← IO.ofExcept (Vive.Frontend.fromFiles (← Vive.Source.load "std/owned_deque.vive" supplied))
  return (source.program, ← IO.ofExcept (check source.program))

private def requireFrame (source : Program) (p : Checked) (name : String) : IO Unit := do
  let cert ← IO.ofExcept ((FrameOccupancy.Composition.certify source p name).mapError reprStr)
  IO.println s!"{name} frame and origin proof across {cert.names}"

private def probe (p : Checked) (name : String) (q : DequeRead.Ring) (i : UInt64)
    (expected : Option Nat) : IO Unit := do
  let proc ← IO.ofExcept (Machine.findProc p name)
  let args := if name == "deque_get" then q.getArgs i else q.frontArgs
  let (.returned ok slots,_) ← IO.ofExcept (Machine.exec p {} 40 (Machine.frame proc args) [] {})
    | throw (IO.userError "unexpected fault")
  let loan := slots[args.size-1]?.join
  let id := match loan with | some (.reference (.owner id _)) => some id | _ => none
  unless ok == expected.isSome && loan.isSome == ok && id == expected do
    throw (IO.userError s!"{name} index {i} returned {repr id}, expected {repr expected}")
  IO.println s!"{name} index {i} returned {repr id}"

def main : IO Unit := do
  let (source,p) ← load
  for name in ["deque_get","deque_front","deque_back","deque_pop_front","deque_pop_back"] do
    requireFrame source p name
  for (name,kind) in [("deque_get",DequeRead.Read.get),("deque_front",.front)] do
    let some cert := DequeRead.certify? p name | throw (IO.userError s!"{name}: no resident proof")
    unless cert.kind == kind do throw (IO.userError s!"{name}: wrong read operation")
    IO.println s!"{name} exact resident, physical frame and memory in {kind.steps} steps"

  -- The three owners carry equal payloads. Their identities distinguish
  -- the logical front and both residents across the wrap.
  let owner := fun id => some (Value.owner id #[7])
  let q : DequeRead.Ring := ⟨3,#[owner 41,owner 73,none,owner 19],3⟩
  probe p "deque_front" q 0 (some 19)
  probe p "deque_back" q 0 (some 73)
  probe p "deque_get" q 1 (some 41)
  probe p "deque_get" q 3 none
  probe p "deque_get" { q with cells := q.cells.set! 0 none } 1 none
  probe p "deque_front" ⟨0,#[],0⟩ 0 none

  for (name,want) in [("deque_pop_front",19),("deque_pop_back",73)] do
    let proc ← IO.ofExcept (Machine.findProc p name)
    for ring in [q,⟨0,#[],0⟩] do
      let some (.reference record) := ring.view | throw (IO.userError "missing deque")
      let (.returned ok slots,_) ← IO.ofExcept (Machine.exec p {} 40 (Machine.frame proc #[some record,none]) [] {})
        | throw (IO.userError "unexpected pop fault")
      let some (Value.record [.indexed count _,.word _]) := slots[0]?.join | throw (IO.userError "lost deque")
      let id := match slots[1]?.join with | some (Value.owner id _) => some id | _ => none
      unless ok == (ring.len != 0) && count == ring.len - 1 && id == (if ok then some want else none) do
        throw (IO.userError s!"{name}: wrong result or length")
      IO.println s!"{name} returned {repr id}, remaining {count}"

  -- Re-admit a broken helper. It keeps the right root and occupancy
  -- but selects another resident in that root.
  let file ← IO.FS.realPath "std/owned_deque.vive"
  let text ← IO.FS.readFile file
  let (badSource,bad) ← load [(file.toString,text.replace "pos -= cap" "pos = 1")]
  requireFrame badSource bad "deque_get"
  probe bad "deque_get" q 1 (some 73)
  unless (DequeRead.certify? bad "deque_get").isNone && (DequeRead.certify? bad "deque_front").isNone do
    throw (IO.userError "wrong resident survived the exact read certificate")
  IO.println "wrong wrap refused by both exact resident proofs"
