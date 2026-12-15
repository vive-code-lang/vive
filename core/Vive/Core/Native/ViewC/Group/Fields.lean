-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Access
import Vive.Core.Native.ViewC.Group.Dispatch
import Vive.Core.Native.ViewC.Group.Locations
import Vive.Core.Native.ViewC.Iteration.Reload
import Vive.Core.Optimize.BitDemand.Audit

/-! Recover the byte footprints from the parsed C workers and validate
    their uses over the corresponding source graph. Each concrete
    variant is checked against the selected plan at its own labels. -/
namespace Vive.Core.Native.ViewC.Group
open BitDemand.Flow (Reads Certificate)

inductive Fields (p : Checked) (root : String) where
  | entire
  | chosen (pick : Reads) (valid : Nonempty (Certificate p root pick))

def Fields.read : Fields p root → Reads
  | .entire => BitDemand.Flow.whole
  | .chosen pick _ => pick

private def plans (all : List (Member p texts)) : Result (Std.HashMap String BitDemand.Plan) := do
  let mut map_ := {}
  for f in all do
    for (ins,pc) in f.proc.code.toList.zipIdx do
      let .step (.byteLoad _ _ _ layout) .. := ins | continue
      let some (.packed t) := f.worker.fetch (C.label pc) | continue
      if t.layout == layout && t.displacement == 0 && t.shift == 0 then continue
      if room : t.displacement + t.layout.bytes ≤ layout.bytes then
        let read : BitDemand.Footprint := ⟨layout,t.layout,t.displacement,t.shift,room⟩
        let key := f.proc.decl.name
        let old := map_.getD key {}
        map_ := map_.insert key {old with windows := old.windows.insert pc read}
      else throw s!"{f.key.1}:{pc}: field exceeds logical extent"
  return map_

def fields (p : Checked) (root : String) (all : List (Member p texts)) : Result (Fields p root) := do
  let plans ← plans all
  if plans.isEmpty then return .entire
  let pick := BitDemand.Flow.selected plans
  let some cert := BitDemand.Flow.audit p root pick | throw "unproved bits after shortened read"
  return .chosen pick ⟨cert⟩

abbrev permittedRead (take : Reads) (f : Member p texts) (a : AccessPlan p root f.proc) (pc : Nat) (loc : String)
    (dst src : Nat) (index : Arg) (l : ByteLayout) (y n : Nat) (t : C.Views.Packed) (projected : Bool) :=
  ∃ bounds, selectedField (take f.proc.decl.name pc l) bounds f.worker.vars dst src index l y n t projected ∧
    (bounds = false → f.position a pc loc (.byteLoad dst src index l))

open C.Views (Block)

/-- Field demand selects the logical payload. The assignment may also
    narrow its private word. Check both choices at the same C label. -/
inductive Action (cfg : Fields p root) (projected : Bool) (f : Member p texts)
    (pc : Nat) (loc : String) (rule : Instr → Block → Prop) : Instr → Block → Prop where
  | regular (intact : BitDemand.Flow.original cfg.read f.proc.decl.name pc ins) (step : rule ins b) :
      Action cfg projected f pc loc rule ins b
  | selected (plan : AccessPlan p root f.proc) (alias : Iteration.Alias f pc loc (.packed t) (.packed original))
      (h : permittedRead cfg.read f plan pc loc dst src index l y n original projected) :
      Action cfg projected f pc loc rule (.step (.byteLoad dst src index l) y n) (.packed t)

private def Fields.check (cfg : Fields p root) (projected : Bool) (f : Member p texts) (plan : AccessPlan p root f.proc)
    (pc : Nat) (loc : String) (ins : Instr) (b : Block) {rule : Instr → Block → Prop}
    (ordinary : (t : Block) → Result (PLift (rule ins t))) : Result (PLift (Action cfg projected f pc loc rule ins b)) :=
  match cfg with
  | .entire => do return ⟨.regular (fun _ _ => rfl) (← ordinary b).down⟩
  | .chosen r _ => do
    if same : BitDemand.Flow.original r f.proc.decl.name pc ins then return ⟨.regular same (← ordinary b).down⟩
    match ins,b with
    | .step (.byteLoad dst src index l) y n,.packed t =>
      let ⟨.packed original,alias⟩ := (Iteration.alias? f pc loc (.packed t)).getD ⟨_,.direct⟩
        | throw "different field operation"
      if h : permittedRead r f plan pc loc dst src index l y n original projected then return ⟨.selected plan alias h⟩
      else throw "unproved shortened field access"
    | _,_ => throw "inconsistent selected field"

def Fields.atLabel (cfg : Fields p root) (projected : Bool) (f : Member p texts) (pc : Nat) (loc : String)
    (rule : Instr → Block → Prop) (ins : Instr) :=
  ∃ b, plain b ∧ f.worker.fetch loc = some b ∧ Action cfg projected f pc loc rule ins (C.Views.Control.target b)

def Fields.readAt (cfg : Fields p root) (projected : Bool) (f : Member p texts) (plan : AccessPlan p root f.proc)
    (pc : Nat) (loc : String) (ins : Instr) {rule : Instr → Block → Prop}
    (ordinary : (t : Block) → Result (PLift (rule ins t))) (site := f.lookup loc) :
    Result (PLift (cfg.atLabel projected f pc loc rule ins)) := do
  let ⟨some b,fetch⟩ := site | throw s!"{f.key.1}:{pc}: missing block"
  if simple : plain b then
    let check := cfg.check projected f plan pc loc ins (C.Views.Control.target b) ordinary
    let step ← check.mapError (fun e => s!"{f.key.1}:{pc}: {e}")
    return ⟨b,simple,fetch,step.down⟩
  throw s!"{f.key.1}:{pc}: unproved loop dispatch"

end Vive.Core.Native.ViewC.Group
