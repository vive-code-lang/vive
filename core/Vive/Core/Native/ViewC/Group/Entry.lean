-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Fields
import Vive.Core.Native.ViewC.Group.Order
import Vive.Core.Native.ViewC.Hoisted.Access

/-! Dispatch at a source instruction. Each target must supply a checked
    statement for that same instruction at its physical label. -/
namespace Vive.Core.Native.ViewC.Group
open C.Views (Block)

inductive DispatchAt (root : String) (f : Member p texts) (pc : Nat)
    (ins : Instr) (loc : String) (at_ : String → Prop) : Prop where
  | direct (run : at_ loc)
  | prepared (fetch : f.worker.fetch loc = some (.calculation (.batch x)))
      (arity : f.wordSuffix) (label : C.Views.Control.Attached f.worker x.target pc)
      (step : at_ x.target)
  | marked (fetch : f.worker.fetch loc = some (.mark o)) (ready : Hoisted.Ready f pc o)
      (here : C.Views.Control.Attached f.worker o.target pc) (actual : at_ o.target)
  | opening (fetch : f.worker.fetch loc = some (.opening o))
      (ready : Iteration.Ready f pc o)
      (yes : C.Views.Control.Attached f.worker o.gate.yes pc) (no : C.Views.Control.Attached f.worker o.gate.no pc)
      (y : at_ o.gate.yes) (n : at_ o.gate.no)
  | choose (t : C.Views.Edges) (fetch : f.worker.fetch loc = some b)
      (count : Choice root f pc ins b t)
      (yes : C.Views.Control.Attached f.worker t.yes pc) (no : C.Views.Control.Attached f.worker t.no pc)
      (y : at_ t.yes) (n : at_ t.no)

def dispatchAt (cfg : Fields p root) (projected : Bool) (f : Member p texts)
    (plan : AccessPlan p root f.proc) (pc : Nat) (ins : Instr) (loc : String)
    (rule : String → Instr → Block → Prop)
    (check : (l : String) → (b : Block) → Result (PLift (rule l ins b))) :
    Result (PLift (DispatchAt root f pc ins loc (fun l => cfg.atLabel projected f pc l (rule l) ins))) := do
  let ⟨some b,fetch⟩ := f.lookup loc | throw s!"{f.key.1}:{pc}: missing block"
  let label := fun l => cfg.atLabel projected f pc l (rule l) ins
  let atTarget := fun l => cfg.readAt projected f plan pc l ins (check l)
  match b with
  | .calculation (.batch x) =>
    if ok : f.wordSuffix ∧ C.Views.Control.Attached f.worker x.target pc then
      return ⟨.prepared fetch ok.1 ok.2 (← atTarget x.target).down⟩
    throw s!"{f.key.1}:{pc}: different motion frame or label"
  | .mark o =>
    let some h := Hoisted.ready? f pc o | throw s!"{f.key.1}:{pc}: unproved flag operands"
    if ok : C.Views.Control.Attached f.worker o.target pc then
      return ⟨.marked fetch h.down ok (← atTarget o.target).down⟩
    throw s!"{f.key.1}:{pc}: different flag target"
  | .opening o =>
    let some valid := Iteration.ready? f pc o | throw s!"{f.key.1}:{pc}: unproved iteration operands"
    branches "iteration" o.gate.yes o.gate.no (.opening (at_ := label) fetch valid.down)
  | b =>
    if let some ⟨t,valid⟩ := choice? f plan.words pc ins b then
      return ← branches "dispatch" t.yes t.no (.choose (at_ := label) t fetch valid)
    let at_ ← cfg.readAt projected f plan pc loc ins (check loc) ⟨some b,fetch⟩
    return ⟨.direct at_.down⟩
where
  branches {r : Prop} (kind yes no : String) (ok : C.Views.Control.Attached f.worker yes pc →
      C.Views.Control.Attached f.worker no pc → cfg.atLabel projected f pc yes (rule yes) ins →
      cfg.atLabel projected f pc no (rule no) ins → r) : Result (PLift r) := do
    if labels : C.Views.Control.Attached f.worker yes pc ∧ C.Views.Control.Attached f.worker no pc then
      let y ← cfg.readAt projected f plan pc yes ins (check yes)
      if eq : yes = no then return ⟨ok labels.1 labels.2 y.down (eq ▸ y.down)⟩
      let n ← cfg.readAt projected f plan pc no ins (check no)
      return ⟨ok labels.1 labels.2 y.down n.down⟩
    throw s!"{f.key.1}:{pc}: different {kind} targets"

end Vive.Core.Native.ViewC.Group
