-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Preflight
import ViveProofs.Renderer.Views.Group.Execution
import ViveProofs.Renderer.Optimization

/-! Connect a typed worker to the source graph through the public
    wrapper and the existing optimizer validator. The symbol comes
    from the call in the actual emitted definition. -/
namespace ViveProofs.Renderer.Views
open Vive Vive.Core Reference Native
open Compiler.Rendered (Request Path composeWith)
open Renderer.Optimization (Completed)
open FrameOccupancy.Composition (Inputs)

structure Artifact (r : Request) (source : Checked) (name : String) (origin : Checked := source) extends Emission r source name origin where
  graph : Checked
  path : Path source name graph
  typed : ∃ notes, Core.Typing.WellTyped graph name notes
  image : ViewC.Group.Image graph name header.wrapper.target product.unit
  arguments : image.definition.worker.params.map C.Views.Variable.mode = header.wrapper.modes
  layout : ViewC.shape image.proc = some (header.wrapper.inputs.map C.Views.Mode.kind,header.wrapper.outputs.length)

private def attach {source graph : Checked} (e : Emission r source name origin) (path : Path source name graph)
    (typed : ∃ notes, Core.Typing.WellTyped graph name notes)
    (im : ViewC.Group.Image graph name e.header.wrapper.target e.product.unit) : Result (Artifact r source name origin) :=
  if passed : im.definition.worker.params.map C.Views.Variable.mode = e.header.wrapper.modes then
    if shape : ViewC.shape im.proc = some (e.header.wrapper.inputs.map C.Views.Mode.kind,e.header.wrapper.outputs.length)
    then .ok ⟨e,graph,path,typed,im,passed,shape⟩ else .error "different source and worker signatures"
  else .error "different C argument passing modes"

def inspect (req : Request) (source : Checked) (root : String) (origin : Checked := source) : Result (Artifact req source root origin) := do
  let e ← certify req source root origin
  let sym := e.header.wrapper.target
  let unit := e.product.unit
  let reader := fun g (_ : Core.Typing.Notes) => ViewC.Group.inspect g root sym unit
  if let .ok t := Core.Typing.certify source root then
    if let .ok im := reader source t.val then
      return ← attach e .direct ⟨_,t.property⟩ im
  let (selected,_) ← source.reachableNamed root
  let lowered ← req.prepare selected root
  let chain ← composeWith source lowered.lowering.graph root sym unit reader
  attach e (.optimized chain.optimization) ⟨_,chain.target.checked.typed⟩ chain.image

variable {result : Renderer.Optimization.Observation}
variable {source graph : Checked} {root : String} {policy : RunPolicy} {m final : Memory} {values : Slots}

theorem completed_path (path : Path source root graph) (orig : source.findProc? root = some q)
    (worker : graph.findProc? root = some t) (inputs : Inputs source.records q.decl values) :
    Completed source q policy values m result final ↔ Completed graph t policy values m result final := by
  cases path with
  | direct => cases Option.some.inj (orig.symm.trans worker); rfl
  | optimized h => exact Renderer.Optimization.completed_certificate h orig worker inputs

namespace Artifact
variable (a : Artifact req source root origin) {args out : C.Views.Slots}

def represents (a : Artifact req source root origin) (ok : Bool) (slots : C.Views.Slots) (result : Optimization.Observation)
    (m : Reference.Memory) :=
  ∃ s, Compiler.Optimization.observed a.image.proc.decl.args.length (.returned ok s) = result ∧
    Typed.Parameters a.graph.records a.image.proc.decl (a.image.proc.decl.liveOnExit ok) s ∧
    Storage a.image.definition.worker.vars.length m s slots

structure Entry (a : Artifact req source root origin) (m : Reference.Memory) (args : Reference.Slots) (values : C.Views.Slots) : Prop where
  original : Inputs source.records a.original.decl args
  target : Inputs a.graph.records a.image.proc.decl args
  holds : Storage a.image.definition.worker.params.length m args values

theorem source_to_c (e : a.Entry m values args) (run : Completed source a.original policy values m result final) :
    ∃ fuel status slots, C.Views.Program.invoke a.product.unit.definitions a.header.wrapper.target fuel args m.regions = .returned status slots final.regions ∧
      a.represents status slots result final ∧ Interleaving.Confined (footprint a.image.definition.worker.params args) m final := by
  obtain ⟨fuel,res,ran,seen⟩ := (completed_path a.path a.selected a.image.found e.original).mp run
  obtain ⟨_,typed⟩ := a.typed
  have agree := Group.validated (policy := policy) a.image typed e.target e.holds fuel
  rw [ran] at agree
  cases c : C.Views.Program.invoke a.product.unit.definitions a.header.wrapper.target fuel args m.regions <;> rw [c] at agree
  case running => contradiction
  case undefined => contradiction
  case returned status slots heap =>
    obtain ⟨logical,_,reply,promised,rfl,held,edit⟩ := agree
    cases reply
    exact ⟨fuel,status,slots,c,⟨logical,seen,promised,held⟩,edit⟩

theorem c_to_source (e : a.Entry m values args) (policy : RunPolicy)
    (run : C.Views.Program.invoke a.product.unit.definitions a.header.wrapper.target fuel args m.regions = .returned status out heap) :
    ∃ result final, Completed source a.original policy values m result final ∧
      heap = final.regions ∧ a.represents status out result final ∧ Interleaving.Confined (footprint a.image.definition.worker.params args) m final := by
  obtain ⟨_,typed⟩ := a.typed
  have agree := Group.validated (policy := policy) a.image typed e.target e.holds fuel
  rw [run] at agree
  obtain ⟨logical,final,ran,promised,rfl,held,edit⟩ := agree
  exact ⟨_,final,(completed_path a.path a.selected a.image.found e.original).mpr ⟨fuel,_,ran,rfl⟩,
    rfl,⟨logical,rfl,promised,held⟩,edit⟩

theorem defined (e : a.Entry m values args) (policy : RunPolicy) (fuel : Nat) :
    C.Views.Program.invoke a.product.unit.definitions a.header.wrapper.target fuel args m.regions ≠ .undefined := by
  obtain ⟨_,typed⟩ := a.typed
  have agree := Group.validated (policy := policy) a.image typed e.target e.holds fuel
  intro failed
  rw [failed] at agree
  exact agree

end Artifact
end ViveProofs.Renderer.Views
