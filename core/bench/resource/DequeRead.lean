-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Equality
import Vive.Compiler.Entries
import Vive.Compiler.Load
import Vive.Core.Declarations.Linked
import Vive.Core.Reference.FrameOccupancy.Composition.Reader
import Vive.Core.Reference.DequeRead

open Vive.Core Vive.Core.Reference

private def load (supplied : Vive.Source.Texts := []) : IO (Checked × (String → IO String)) := do
  let files ← Vive.Source.load "std/owned_deque.vive" supplied
  let p ← IO.ofExcept (Vive.Compiler.fromFiles files)
  let member := Vive.Compiler.Entries.inspectFile p files files.texts.head!.1
  return (p,fun name => IO.ofExcept (member name))

private def requireFrame (p : Checked) (name : String) : IO Unit := do
  let cert ← IO.ofExcept ((FrameOccupancy.Composition.certify p.declarations p name).mapError reprStr)
  IO.println s!"{name} frame and origin proof across {cert.names}"

private def probe (p : Checked) (name : String) (q : DequeRead.Ring) (i : UInt64)
    (expected : Option Nat) : IO Unit := do
  let proc ← IO.ofExcept (Machine.findProc p name)
  let args := if proc.decl.sourceName == "deque_get" then q.getArgs i else q.frontArgs
  let (.returned ok slots,_) ← IO.ofExcept (Machine.exec p {} 40 (Machine.frame proc args) [] {})
    | throw (IO.userError "unexpected fault")
  let loan := slots[args.size-1]?.join
  let id := match loan with | some (.reference (.owner id _)) => some id | _ => none
  unless ok == expected.isSome && loan.isSome == ok && id == expected do
    throw (IO.userError s!"{name} index {i} returned {repr id}, expected {repr expected}")
  IO.println s!"{name} index {i} returned {repr id}"

def main : IO Unit := do
  let (p,member) ← load
  let get ← member "deque_get"
  let front ← member "deque_front"
  let back ← member "deque_back"
  let popFront ← member "deque_pop_front"
  let popBack ← member "deque_pop_back"
  for name in [get,front,back,popFront,popBack] do
    requireFrame p name
  for (name,kind) in [(get,DequeRead.Read.get),(front,.front)] do
    let some cert := DequeRead.certify? p name | throw (IO.userError s!"{name}: no resident proof")
    unless cert.kind == kind do throw (IO.userError s!"{name}: wrong read operation")
    IO.println s!"{name} exact resident, physical frame and memory in {kind.steps} steps"

  -- The three owners carry equal payloads. Their identities distinguish
  -- the logical front and both residents across the wrap.
  let owner := fun id => some (Value.owner id #[7])
  let q : DequeRead.Ring := ⟨3,#[owner 41,owner 73,none,owner 19],3⟩
  probe p front q 0 (some 19)
  probe p back q 0 (some 73)
  probe p get q 1 (some 41)
  probe p get q 3 none
  probe p get { q with cells := q.cells.set! 0 none } 1 none
  probe p front ⟨0,#[],0⟩ 0 none

  for (name,want) in [(popFront,19),(popBack,73)] do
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
  let file ← IO.FS.realPath "std/deque_storage.vive"
  let text ← IO.FS.readFile file
  let (bad,changed) ← load [(file.toString,text.replace "pos -%= cap" "pos = 1")]
  let get ← changed "deque_get"
  let front ← changed "deque_front"
  requireFrame bad get
  probe bad get q 1 (some 73)
  unless (DequeRead.certify? bad get).isNone && (DequeRead.certify? bad front).isNone do
    throw (IO.userError "wrong resident survived the exact read certificate")
  IO.println "wrong wrap refused by both exact resident proofs"
