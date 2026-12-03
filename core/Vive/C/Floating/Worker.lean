-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker
import Vive.C.Floating.Parser

/-!
# Floating-point C workers

The parser shares the scalar C function grammar for its signature,
automatic storage, entry jump and labeled blocks. A block returns
its exit status, transfers control, or executes an assignment. The caller
supplies an address for each allocated object. A result records the
status and the physical store at return.
-/

namespace Vive.C.Floating

open Scalar (Tokens Address Store Exit Status)

inductive Block where
  | call (site : Scalar.Invocation)
  | transfer (fragment : Fragment)
  | control (test : Option (Scalar.Expr × String)) (next : String)
  | ret (ok : Bool)
  deriving DecidableEq, Repr

abbrev Worker := Scalar.Worker Block

private def Parser.block : Tokens → Option (Block × Tokens)
  | .name "return" :: .name "true" :: .symbol ";" :: rest => some (.ret true, rest)
  | .name "return" :: .name "false" :: .symbol ";" :: rest => some (.ret false, rest)
  | ts => do
    if let some (site, tail) := Scalar.Parser.invocation ts then return (.call site, tail)
    if let some (f, tail) := Parser.fragment ts then return (.transfer f, tail)
    let (test, tail) ← Parser.branch ts
    let (next, tail) ← Scalar.Parser.jump tail
    return (.control test next, tail)

def Parser.parseWorker (text : String) : Option Worker :=
  Scalar.Parser.parseWorkerWith block text expandLimits

def Worker.step (w : Worker) (host : Platform) (addr : Address) (state : Exit) : Status :=
  match w.fetch state.label with
  | none | some (.call _) => .undefined
  | some (.ret ok) => .returned ok state.store
  | some (.control test next) =>
    match redirect ((Scalar.State.enter [] state.store).lookup addr) test with
    | none => .undefined
    | some label => .running ⟨label.getD next, state.store⟩
  | some (.transfer block) =>
    match block.exec host addr state.store with
    | none => .undefined
    | some out => .running out

def Worker.run (w : Worker) (host : Platform) (addr : Address) : Nat → Exit → Status
  | 0, state => .running state
  | n+1, state =>
    match w.step host addr state with
    | .running next => w.run host addr n next
    | stopped => stopped

def runWorker (text : String) (host : Platform) (addr : Address) (fuel : Nat) (store : Store) : Status :=
  match Parser.parseWorker text with
  | none => .undefined
  | some w => w.run host addr fuel ⟨w.entry, store⟩

end Vive.C.Floating
