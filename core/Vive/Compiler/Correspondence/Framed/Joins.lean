-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Primitives
import Vive.Surface.Frame.Parser

/-! Each parallel arm captures its scalar inputs before launch. Joined
    refusal still passes through the ordinary source handler. A named
    five-way continuation distinguishes all result combinations. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site)
open Surface.Frame (CallMode)

def outcomes (yes no : String) := [yes, no, no, no, no]

theorem emitBranch_join (args : List String) (yes no : String) :
    Surface.Frame.emitBranch site ("parallel" :: args) yes no =
      Surface.Frame.emit site ("parallel" :: args ++ "->" :: outcomes yes no) := by
  simp [Surface.Frame.emitBranch, outcomes, List.append_assoc]

def snapshotInput (site : Site) (mode : CallMode) (actual : String)
    (expected : Option String := none) : Read String := do
  request actual mode
  unless mode matches .read | .value do return actual
  let some ty := (← get).types[actual]? <|> expected | return actual
  let some scalar := (← read).source.environment.shapes.scalar? ty | return actual
  let copy ← temporary ty
  effect site (if scalar == .word then "set" else "dup") [copy, actual]
  return copy

def workerSlots (site : Site) (target : String) (sig : Surface.Frame.Callable)
    (places : List String) : Read (List String) := do
  let fs := sig.frame.formals
  unless fs.length == places.length do return target :: places
  let slots ← (fs.zip places).mapM fun (f, p) => snapshotInput site (sig.mode f) p f.type
  let some closure := (← read).localCalls[target]? | return target :: slots
  let hidden ← closure.actuals.mapM fun (p, m) => snapshotInput site m p
  return closure.target :: slots ++ hidden

private def worker (site : Site) (op : Operation) : Read (List String) := do
  let target := resolveTarget (← read) op.target
  let args ← actuals site op target
  let some sig := args.signature | return target :: args.places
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
