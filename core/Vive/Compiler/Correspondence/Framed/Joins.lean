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
  let some (ty,op) := mode.workerCopy? ctx.calls ctx.source.environment.shapes (← get).types actual expected | return actual
  let copy ← temporary ty
  effect site op [copy, actual]
  return copy

def workerFrame (site : Site) (target : String) (sig : Surface.Frame.Callable)
    (places : List String) : Read Surface.Frame.WorkerFrame := do
  let sig ← if !sig.typeParams.isEmpty && places.contains "_" then do
      let ctx ← read
      let r ← ctx.calls.inferPlaces sig none (sig.frame.formals.zip places) typeOf (ctx.source.defaults.hint? ctx.calls.nominals)
      pure (r.toOption.getD sig)
    else pure sig
  let slots ← (sig.frame.formals.zip places).mapM fun (f,p) => do
    if !f.live && p == "_" then
      return (f, ← resultSlot site (sig.frame.withTypes fun kind => (kind f).getD "word") (scratch := true))
    return (f, ← snapshotInput site (sig.mode f) p f.type)
  let some closure := (← read).localCalls[target]? | return (sig.applied target,slots)
  let hidden ← closure.actuals.mapM fun (p,m) => do
    let f := m.captured p (← typeOf p)
    return (f, ← snapshotInput site m p f.type)
  return (closure.target,slots ++ hidden)

def workerReader (site : Site) (src ty : String) (open? : Option String) : Read String := do
  let dst ← temporary ty
  if let some op := open? then
    let n ← temporary "word"
    effect site "read.place" [n,src,"len"]
    effect site op [dst,src,"0",n] .propagate
  else effect site "borrow.place" [dst,src]
  return dst

def workerSlots (site : Site) (target : String) (sig : Surface.Frame.Callable)
    (places : List String) : Read Surface.Frame.WorkerOperands := do
  unless sig.frame.entry.length == places.length do return .raw (workerCut target places)
  let layout := sig.layout
  let (_,individuals) := layout.individuals 0 places
  return .declared (← workerFrame site target sig individuals) {} (layout.markers places)

structure WorkerOperands where
  frame : Surface.Frame.WorkerOperands
  bindings? : Option (Arguments × CallFrame) := none

private def WorkerOperands.preparing (w : WorkerOperands) (op : Read α) : Read α :=
  w.bindings?.elim op (fun (args,_) => args.preparing op)

private def WorkerOperands.roles (w : WorkerOperands) :=
  w.bindings?.elim [] (·.2.signature.inputs)

private def WorkerOperands.inputs (w : WorkerOperands) :=
  w.bindings?.elim [] (·.1.inputs)

/-- Windows replace visible inputs. The final physical frame also
    includes the hidden captures of a lexical function. -/
private def WorkerOperands.granted (w : WorkerOperands) (inputs : Array NamedInput) : Array String :=
  (w.frame.slots.map fun (f,src) =>
    match inputs.find? (·.formal == f.name) with
    | some x => if x.slot != x.actual then x.slot else src
    | none => src).toArray

def parallelWorkers (site : Site) (left right : WorkerOperands) : Read (List String) := do
  let inputs := left.inputs ++ right.inputs
  let slots := left.frame.slots ++ right.frame.slots
  let places ← if inputs.any (·.bounds?.isSome) then do
      let roles := left.roles ++ right.roles
      let terms (w : WorkerOperands) := w.bindings?.elim [] (·.1.expanded)
      let loans ← left.preparing (right.preparing (lend site roles inputs.toArray #[] (terms left ++ terms right).toArray))
      let size := left.inputs.length
      pure (left.granted (loans.extract 0 size) ++ right.granted (loans.extract size loans.size))
    else pure (slots.map Prod.snd).toArray
  let ctx ← read
  let places ← ctx.calls.workerReaders slots places (some ctx.source.signature) typeOf (workerReader site)
  return left.frame.joined right.frame places

private def WorkerOperands.release (w : WorkerOperands) : Surface.Frame.WorkerRelease :=
  w.bindings?.elim {} fun (args,frame) => .prepare frame.signature args.owners

private def worker (site : Site) (op : Operation) (ready : Option FrameInputs) (cuts : WorkerCaptures) :
    Read (WorkerOperands × WorkerCaptures) := do
  if let some p := ready then
    let (args,next) ← p.callee.taskInputs p.inputs cuts (some p.outputs)
    let frame ← CallFrame.physical site p.callee.signature args.row p.outputs
    let operands ← workerSlots site p.callee.target.text frame.signature frame.row
    return (⟨operands,some (args,frame)⟩,next)
  let target ← liftM ((← read).targetAt op.callee)
  let args ← actuals site op target
  return (⟨.raw (workerCut args.symbol args.places),none⟩,cuts)

def joined (site : Site) (lhs rhs : Operation) (exit : JoinExit) : Read Unit := do
  let l ← lhs.frameInputs? site .next true
  let r ← rhs.frameInputs? site .next true
  let fields (ready : Option FrameInputs) : Array (Surface.Frame.WorkerField NamedInput) :=
    ready.elim #[] fun p => (p.inputs.filterMap (Surface.Frame.WorkerField.edit? ∘ Input.term)).toArray
  let (left,cuts) ← worker site lhs l {fields := fields l ++ fields r}
  let (right,_) ← left.preparing (worker site rhs r cuts)
  let args ← parallelWorkers site left right
  let call := fun targets => do
    let (labels,tails) ← left.release.routes right.release targets label
    effect site "parallel" (args ++ "->" :: labels)
    for ((target,slots),at_) in tails do
      mark site at_
      for words in slots do effect site words.head! words.tail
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
