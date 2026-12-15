-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.EffectSummary
import Vive.Core.Optimize.Loops.Facts
import Vive.Core.Native.ViewC.Rules
import Vive.Core.Native.ViewC.Group.Intervals
import Vive.Core.Native.ViewC.Group.Routing
import Vive.Core.Range.Select
import Vive.Core.Optimize.Elision
import Vive.Core.Optimize.Loops.Inputs
import Vive.Core.Optimize.Elision.Retention

/-! Recover omitted tests at the exact access of the selected graph.
    The minimum extent of a helper view may depend on the public
    root, including its callers' window arguments. -/
namespace Vive.Core.Native.ViewC.Group
open Optimizer

structure Extents (p : Checked) (name : String) where
  inputs : InputPlan
  held : InputPlan.retention p inputs
  preserves : RetainsInputs p inputs
  incoming : Elision.Incoming p inputs
  root : incoming.root = name

def extents (p : Checked) (name : String) : Extents p name :=
  let inputs := InputPlan.analyze p
  if held : InputPlan.retention p inputs ∧ RetainsInputs p inputs then
    let known := Loops.Inputs.build p name (some inputs)
    ⟨inputs,held.1,held.2,Elision.incoming p name inputs known.extents,rfl⟩
  else ⟨{},by simp [InputPlan.retention],by simp [RetainsInputs],Elision.incoming p name {} {},rfl⟩

/-- The selected root supplies word ranges and byte extents to every worker. -/
structure AccessContext (p : Checked) (root : String) where
  extents : Thunk (Extents p root)
  words : Compiler.Optimization.Intervals.Program.Tables p root .unrestricted

def accessContext (p : Checked) (root : String) : AccessContext p root :=
  ⟨Thunk.mk (fun _ => extents p root),Compiler.Optimization.Intervals.Program.tables p root .unrestricted⟩

/-- Passing the frame planner as a parameter lets Lean elaborate the
    dependent `localSites` field without unfolding the planner. -/
structure AccessPlan (p : Checked) (root : String) (q : CheckedProc)
    (prepare : InputPlan → Elision.Frames := fun inputs => Elision.Frames.prepare (CallFrame.bodies p) inputs q) where
  words : Incoming p root q
  stored : Thunk (StoredWord.Plan q)
  context : Thunk (Extents p root)
  localSites : Thunk (Elision.Sites q (prepare context.get.inputs))
  groups : Thunk (List (FixedGroups.Preflight.Field q))
  ranges : Thunk (Range.Plan q)
  gaps : Thunk (GapPlan.Plan q)

def AccessContext.plan (ctx : AccessContext p root) (stored : Thunk (StoredWord.Plan q)) : AccessPlan p root q :=
  { stored, words := ctx.words.worker q, context := ctx.extents
    localSites := Thunk.mk fun _ =>
      let frames := Elision.Frames.prepare (CallFrame.bodies p) ctx.extents.get.inputs q
      let sites := Analysis.Indexed.filterMapArray q.code fun pc ins => (Access.atInstr ins).map fun _ => pc
      let info := Loops.discover q
      let hints := if info.regions.isEmpty then {} else
        let defs := Loops.Definitions.build q (.standalone q) info
        Elision.hintsOf (info.regions.map (defs.facts ·))
      Elision.selectSites q frames {} hints sites.toArray
    groups := Thunk.mk fun _ => FixedGroups.Preflight.analyze q
    ranges := Thunk.mk fun _ => Range.select q
    gaps := Thunk.mk fun _ => GapPlan.planAccesses q }

namespace AccessPlan
variable (a : AccessPlan p root q) (pc : Nat)

def window (slot : Nat) (index : Arg) (width : Nat) :=
  ((a.context.get.incoming.rows.getD q.decl.name []).lookup slot).any fun len =>
    (a.stored.get.upper? pc index).any fun i => i + width ≤ len

def position (op : Op) :=
  (Access.ofOp op).any fun addr =>
    a.window pc addr.owner addr.index addr.width ||
    (Elision.sameAddress q pc op && a.localSites.get.pcs.contains pc) ||
    a.gaps.get.proves (.indexed pc addr.owner addr.index addr.width) ||
    match addr.index with
    | .lit _ => false
    | .reg i => a.groups.get.any (·.admits pc addr.owner i addr.width)

def positionAt (op : Op) (gates : List (Nat × Nat)) :=
  a.position pc op || (Access.ofOp op).any fun addr =>
    let plan := a.ranges.get
    let hot := plan.guards.all gates.contains
    addr.width == 1 && plan.admits hot pc addr.owner addr.index

def fits : Op → Bool
  | .byteStore _ _ value layout => (a.stored.get.upper? pc value).any (· ≤ layout.maxValue.toNat)
  | _ => true
end AccessPlan

def bounds (t : C.Views.Transfer) := decide (t.checks.bounds = .checked)

def Member.position (f : Member p texts) (a : AccessPlan p root f.proc) (pc : Nat) (loc : String) (op : Op) :=
  a.positionAt pc op (f.under loc) || Ordinal.proves f.ordinals.get loc pc op (earlier := true)

abbrev permitted (f : Member p texts) (a : AccessPlan p root f.proc) (pc : Nat) (loc : String)
    (op : Op) (yes no : Nat) (cond_ : Option C.Scalar.Expr) (t : C.Views.Transfer) :=
  byteWith (bounds t) t.checks.size f.worker.vars cond_ t op ∧
  t.success = C.label yes ∧ (cond_.isSome → t.failure = some (C.label no)) ∧
  (bounds t = false → f.position a pc loc op) ∧ (t.checks.size = false → a.fits pc op)

abbrev permittedField (projected : Bool) (f : Member p texts) (a : AccessPlan p root f.proc) (pc : Nat) (loc : String)
    (op : Op) (yes no : Nat) (t : C.Views.Packed) :=
  ∃ bounds size, packedWith bounds size f.worker.vars yes no t op projected ∧
    (bounds = false → f.position a pc loc op) ∧ (size = false → a.fits pc op)

end Vive.Core.Native.ViewC.Group
