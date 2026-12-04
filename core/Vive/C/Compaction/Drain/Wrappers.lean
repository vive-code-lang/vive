-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Rearrange.Reader
import Vive.C.Compaction.Into.Reader
import Vive.C.Resources.Registry

/-! Resolve assignments and passes of the single-field drain and iterator
records to their cursor leaves. The catalog checks both complete typedefs
and any shared reference aliases used by a worker. -/
namespace Vive.C.Compaction.Drain
open Scalar (Place)
open Objects (Variable)

structure Types where
  inner : Into.Types
  outer : String
  outerRef : String
  innerRef : String
  cursorRef : String
  deriving Repr,DecidableEq

def Layout (decls : List String) (t : Types) :=
  let ts := (Resources.read decls).types
  ts.lookup t.outer = some (.product [t.inner.wrapper]) ∧
    ts.lookup t.inner.wrapper = some (.product ["vv_compact"]) ∧
    t.outer ≠ t.inner.wrapper ∧ t.outer ≠ "vv_compact" ∧ t.inner.wrapper ≠ "vv_compact"

instance : Decidable (Layout ds t) := by unfold Layout; infer_instance

def References (decls : List String) (t : Types) :=
  Into.Present decls (Into.pointer · t.outerRef t.outer) ∧
    Into.Present decls (Into.pointer · t.innerRef t.inner.wrapper) ∧
    Into.Present decls (Into.pointer · t.cursorRef "vv_compact")

instance : Decidable (References ds t) := by unfold References; infer_instance

def Types.depth (t : Types) (name : String) := if name = t.outer then 2 else if name = t.inner.wrapper then 1 else 0

def Types.target (t : Types) (v : Variable) : String :=
  if v.ty = t.outerRef then t.outer else if v.ty = t.innerRef then t.inner.wrapper else v.ty

def Types.fields (t : Types) (vars : List Variable) : Place → Nat
  | .name name | .deref (.name name) =>
    ((vars.find? (fun v => v.name == name)).map (fun v => t.depth (t.target v))).getD 0
  | .field p "f0" => t.fields vars p - 1
  | _ => 0

def Types.lower (t : Types) (vars : List Variable) (ins : Instruction) : Instruction :=
  let depth := t.fields vars
  let infer := fun (arg : Argument) => { arg with depth := depth arg.place }
  match ins with
  | .test (.copy d s) y n =>
    if depth d = depth s then .test (.copy (project d (depth d)) (project s (depth s))) y n else ins
  | .invoke fn ⟨a,b⟩ y n =>
    if depth a = 0 ∧ depth b = 0 then ins else .apply_ fn [infer (.addr a),infer (.addr b)] y n
  | .apply_ fn args y n => .apply_ fn (args.map infer) y n
  | _ => ins

def Types.expand (t : Types) (worker : Worker) : Worker :=
  let vars := worker.params ++ worker.locals
  if worker.params.any (fun v => t.target v == t.outer) then
    { worker with blocks := worker.blocks.map fun (pc,op) => (pc,t.lower vars op) }
  else worker

def reaches (types : Resources.Types) : Nat → String → Option String
  | 0,ty => some ty
  | n+1,ty => do
    let some (.product [field]) := types.lookup ty | none
    reaches types n field

theorem Layout.single (h : Layout decls t) (ty : String) (wrapped : 0 < t.depth ty) :
    reaches (Resources.read decls).types (t.depth ty) ty = some "vv_compact" := by
  obtain ⟨outer,inner,ne,_,_⟩ := h
  by_cases l : ty = t.outer
  · simp [Types.depth,l,reaches,outer,inner]
  by_cases r : ty = t.inner.wrapper
  · simp [Types.depth,r,Ne.symm ne,reaches,inner]
  · simp [Types.depth,l,r] at wrapped

end Vive.C.Compaction.Drain
