-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker
import Vive.C.Floating.Parser
import Vive.C.Floating.WorkerCall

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
  | call (site : WorkerCall)
  | transfer (fragment : Fragment)
  | compound (fragment : Scalar.Fragment)
  | control (test : Option (Scalar.Expr × String)) (next : String)
  | ret (ok : Bool)
  deriving DecidableEq, Repr

abbrev Worker := Scalar.Worker Block

def importFragment : Scalar.Fragment → Block
  | ⟨[],[],dest⟩ => .control none dest
  | ⟨[],[.branch test label],dest⟩ => .control (some (test,label)) dest
  | ⟨[],[.assign (.outer obj) rhs],dest⟩ => .transfer ⟨none,obj,.integer rhs,dest⟩
  | ⟨[],[.branch test label,.assign (.outer obj) rhs],dest⟩ => .transfer ⟨some (test,label),obj,.integer rhs,dest⟩
  | f => .compound f

def adapt : Scalar.Block → Block
  | .call site => .call ⟨site,[]⟩
  | .ret ok => .ret ok
  | .transfer f => importFragment f

def adopted (w : Scalar.Worker) : Worker :=
  { w with blocks := w.blocks.map fun (label,body) => (label,adapt body) }

private def Parser.block : Tokens → Option (Block × Tokens)
  | .name "return" :: .name "true" :: .symbol ";" :: rest => some (.ret true, rest)
  | .name "return" :: .name "false" :: .symbol ";" :: rest => some (.ret false, rest)
  | ts => do
    if let some (site, tail) := Parser.invocation ts then return (.call site, tail)
    if let some (f, tail) := Parser.fragment ts then return (.transfer f, tail)
    if let some (words,tail) := Scalar.Parser.fragment ts then return (adapt (.transfer words),tail)
    let (test, tail) ← Parser.branch ts
    let (next, tail) ← Scalar.Parser.jump tail
    return (.control test next, tail)

def Parser.parseWorker (text : String) : Option Worker :=
  Scalar.Parser.parseWorkerWith block text expandLimits <|> (Scalar.Parser.parseWorkerExpanded text expandLimits).map adopted

theorem Parser.unique {text : String} {w : Worker} (h : Parser.parseWorker text = some w) :
    (w.vars.map Scalar.Variable.name).Nodup := by
  unfold Parser.parseWorker at h
  cases known : Scalar.Parser.parseWorkerWith Parser.block text Parser.expandLimits with
  | some v =>
    simp [known] at h
    subst w
    obtain ⟨_,read,eq⟩ := Option.map_eq_some'.mp known
    rw [← eq]
    exact (of_decide_eq_true (Option.filter_eq_some.mp read).2).1
  | none =>
    simp only [known] at h
    obtain ⟨v,hit,rfl⟩ := Option.map_eq_some'.mp h
    exact Scalar.Parser.uniqueExpanded hit

def Worker.step (w : Worker) (host : Platform) (addr : Address) (state : Exit) : Status :=
  match w.fetch state.label with
  | none | some (.call _) => .undefined
  | some (.ret ok) => .returned ok state.store
  | some (.control test next) =>
    match redirect ((Scalar.State.enter [] state.store).lookup addr) test with
    | none => .undefined
    | some label => .running ⟨label.getD next, state.store⟩
  | some (.compound block) =>
    match block.exec addr state.store with
    | none => .undefined
    | some out => .running out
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
