-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Primitives
import Vive.Surface.Frame.Parser

/-! Each parallel arm captures its scalar inputs before launch. Joined
    refusal still passes through the ordinary source handler. A named
    five-way continuation distinguishes all result combinations. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site)
open Surface.Frame (CallMode workerCut)

def outcomes (yes no : String) := [yes, no, no, no, no]

theorem emitBranch_join (args : List String) (yes no : String) :
    Surface.Frame.emitBranch site ("parallel" :: args) yes no =
      Surface.Frame.emit site ("parallel" :: args ++ "->" :: outcomes yes no) := by
  simp [Surface.Frame.emitBranch, outcomes, List.append_assoc]

def snapshotInput (site : Site) (mode : CallMode) (actual : String)
    (expected : Option String := none) : Read String := do
  request actual mode
  let ctx ← read
  let some ty := (← get).types[actual]? <|> Surface.Frame.immediateType? actual <|> expected | return actual
  let some op := mode.workerCopy? ctx.calls ctx.source.environment.shapes ty | return actual
  let copy ← temporary ty
  effect site op [copy, actual]
  return copy

def workerFrame (site : Site) (target : String) (sig : Surface.Frame.Callable)
    (places : List String) : Read (String × List (Source.Formal × String)) := do
  let slots ← (sig.frame.formals.zip places).mapM fun (f,p) => do
    return (f, ← snapshotInput site (sig.mode f) p f.type)
  let some closure := (← read).localCalls[target]? | return (sig.applied target,slots)
  let hidden ← closure.actuals.mapM fun (p,m) => do
    let f : Source.Formal := {
      name := p, type := ← typeOf p, live := true
      mode := if m == .edit then .edit else if m == .read then .read else .place}
    return (f, ← snapshotInput site m p f.type)
  return (closure.target,slots ++ hidden)

def workerSlots (site : Site) (target : String) (sig : Surface.Frame.Callable)
    (places : List String) : Read (List String) := do
  unless sig.frame.entry.length == places.length do return workerCut target places
  let layout := sig.layout
  let (_,individuals) := layout.individuals 0 places
  let (name,slots) ← workerFrame site target sig individuals
  return workerCut name (Surface.Frame.restoreMarkers (layout.markers places) (slots.map Prod.snd))

structure WorkerOperands where
  words : List String
  bindings? : Option (Arguments × CallFrame) := none

private def WorkerOperands.preparing (w : WorkerOperands) (op : Read α) : Read α :=
  w.bindings?.elim op (fun (args,_) => args.preparing op)

private def WorkerOperands.roles (w : WorkerOperands) :=
  w.bindings?.elim [] (·.2.signature.inputs)

private def WorkerOperands.inputs (w : WorkerOperands) :=
  w.bindings?.elim [] (·.1.inputs)

/-- Replace only granted input slots. Scalar snapshots and hidden closure
    slots already carry the values read at worker preparation. -/
private def WorkerOperands.granted (w : WorkerOperands) (inputs : Array NamedInput) : List String := Id.run do
  let some (_,frame) := w.bindings? | return w.words
  let mut slots := w.words.toArray
  for (field,i) in frame.signature.frame.entry.zipIdx do
    let .slot f := field | continue
    if let some x := inputs.find? (·.formal == f.name) then
      if x.slot != x.actual then slots := slots.set! (i+1) x.slot
  return slots.toList

def parallelWorkers (site : Site) (left right : WorkerOperands) : Read (List String) := do
  let inputs := left.inputs ++ right.inputs
  unless inputs.any (·.bounds?.isSome) do return left.words ++ "|" :: right.words
  let roles := left.roles ++ right.roles
  let terms (w : WorkerOperands) := w.bindings?.elim [] (·.1.expanded)
  let loans ← left.preparing (right.preparing (lend site roles inputs.toArray #[] (terms left ++ terms right).toArray))
  let size := left.inputs.length
  return left.granted (loans.extract 0 size) ++ "|" :: right.granted (loans.extract size loans.size)

private def WorkerOperands.release (w : WorkerOperands) : Surface.Frame.WorkerRelease :=
  w.bindings?.elim {} fun (args,frame) => .prepare frame.signature (args.owners.map Prod.fst)

private def worker (site : Site) (op : Operation) (cuts : Windows.Saved) :
    Read (WorkerOperands × Windows.Saved) := do
  if let some p ← op.frameInputs? site .next true then
    let (args,next) ← p.callee.taskInputs p.inputs cuts (some p.outputs)
    let frame ← CallFrame.physical site p.callee.signature args.row p.outputs
    let words ← workerSlots site p.callee.target.text frame.signature frame.row
    return (⟨words,some (args,frame)⟩,next)
  let target ← liftM ((← read).targetAt op.callee)
  let args ← actuals site op target
  return (⟨workerCut args.symbol args.places,none⟩,cuts)

def joined (site : Site) (lhs rhs : Operation) (exit : JoinExit) : Read Unit := do
  let (left,cuts) ← worker site lhs {}
  let (right,_) ← left.preparing (worker site rhs cuts)
  let args ← parallelWorkers site left right
  let call := fun targets => do
    let (labels,tails) ← left.release.routes right.release targets label
    effect site "parallel" (args ++ "->" :: labels)
    for ((target,slots),at_) in tails do
      mark site at_
      for slot in slots do effect site "drop" [slot]
      goto site target
  match exit with
  | .distinct labels => call labels
  | .group edge =>
    routed site edge fun route => do
      match route with
      | .branch yes no => call (outcomes yes no)
      | .otherwise no =>
        let yes ← label
        call (outcomes yes no)
        mark site yes
      | .propagate =>
        let yes ← label
        let no ← label
        call (outcomes yes no)
        mark site no
        decline site
        mark site yes
      | .target both => call (outcomes both both)
      | other => effect site "parallel" args other

end Vive.Compiler.Correspondence.Framed
