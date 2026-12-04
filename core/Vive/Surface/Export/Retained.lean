-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Worklist
import Vive.Surface.Export.Body

/-! After inlining, follow the remaining calls before numbering definitions.
    A selected callee can still be required for a slice or a dispatch. -/
namespace Vive.Surface.Export.Retained
open Source Analysis

structure Frames where
  required : Std.HashSet String := {}
  bodies : Std.HashMap String Declaration := {}
  workers : Std.HashSet String := {}
  called : Std.HashSet String := {}
  deriving Inhabited

abbrev Queue := List String × Frames

/-- Mark at enqueue time. A second edge to a pending frame keeps its place. -/
@[inline] def demand (ctx : Inlining.Context) (worker : Bool) (work : Queue) (child : String) : Queue :=
  let (pending,frames) := work
  let frames := if worker then {frames with workers := frames.workers.insert child}
    else {frames with called := frames.called.insert child}
  if ctx.declarations.contains child && !frames.required.contains child then
    (child :: pending, {frames with required := frames.required.insert child})
  else (pending,frames)

def collect (ctx : Inlining.Context) (work : Queue) (line : Line) : Queue :=
  let ins := (Source.statement line.words).2
  let worker := ["parallel","fork"].contains (ins.headD "")
  (Source.Targets.names ins).foldl (demand ctx worker) work

def frame (ctx : Inlining.Context) (entry : String) (named : Bool) (name : String) :=
  rebuild (ctx.declarations.get! name) ctx.symbols ctx.declarations ctx.selected (name != entry && named) ctx.entryChecks

def visit (ctx : Inlining.Context) (entry : String) (named : Bool) : Worklist.Visitor String Frames :=
  fun name pending frames => do
    let d ← frame ctx entry named name
    let frames := {frames with bodies := frames.bodies.insert name d}
    return d.body.foldl (collect ctx) (pending,frames)

def seed (entry : String) : Frames := { required := ({} : Std.HashSet String).insert entry }

def discover (ctx : Inlining.Context) (entry : String) (named : Bool) :=
  Worklist.run [entry] (seed entry) (visit ctx entry named)

end Vive.Surface.Export.Retained
