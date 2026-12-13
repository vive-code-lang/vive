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
  let some ty := (← get).types[actual]? <|> expected | return actual
  let some op := mode.workerCopy? ctx.calls ctx.source.environment.shapes ty | return actual
  let copy ← temporary ty
  effect site op [copy, actual]
  return copy

def workerFrame (site : Site) (target : String) (sig : Surface.Frame.Callable)
    (places : List String) : Read (String × List (Source.Formal × String)) := do
  let slots ← (sig.frame.formals.zip places).mapM fun (f,p) => do
    return (f, ← snapshotInput site (sig.mode f) p f.type)
  let some closure := (← read).localCalls[target]? | return (target,slots)
  let hidden ← closure.actuals.mapM fun (p,m) => do
    let f : Source.Formal := {
      name := p, type := ← typeOf p, live := true
      mode := if m == .edit then .edit else if m == .read then .read else .place}
    return (f, ← snapshotInput site m p f.type)
  return (closure.target,slots ++ hidden)

def workerSlots (site : Site) (target : String) (sig : Surface.Frame.Callable)
    (places : List String) : Read (List String) := do
  unless sig.frame.formals.length == places.length do return workerCut target places
  let (name,slots) ← workerFrame site target sig places
  return workerCut name (slots.map Prod.snd)

private def worker (site : Site) (op : Operation) : Read (List String) := do
  let target := resolveTarget (← read) op.target
  let args ← actuals site op target
  let some sig := args.signature | return workerCut target args.places
  workerSlots site target sig args.places

def joined (site : Site) (lhs rhs : Operation) (exit : JoinExit) : Read Unit := do
  let left ← worker site lhs
  let right ← worker site rhs
  let args := left ++ "|" :: right
  let call := fun labels => effect site "parallel" (args ++ "->" :: labels)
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
      | other => effect site "parallel" args other

end Vive.Compiler.Correspondence.Framed
