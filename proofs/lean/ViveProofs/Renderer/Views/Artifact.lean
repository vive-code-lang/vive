-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Preflight
import ViveProofs.Renderer.Views.Group.Execution
import ViveProofs.Renderer.Optimization

/-! Relate the selected source to the C worker group in both
    directions. A private check supplies the emitted worker symbol.
    A public check takes it from the wrapper's call. -/
namespace ViveProofs.Renderer.Views
open Vive Vive.Core Reference Native
open Compiler.Rendered (Request Path)
open Renderer.Optimization (Completed)
open FrameOccupancy.Composition (Inputs)

abbrev Artifact (r : Request) (source : Checked) (name : String) (origin : Checked := source) (profile : Option Bool := none) :=
  Compiler.Rendered.Views.Artifact r source name (Compiler.Rendered.Views.Profile.output profile (r.emit origin name))

def inspect (req : Request) (source : Checked) (root : String) (origin : Checked := source) (profile : Option Bool := none) :
    Result (Artifact req source root origin profile) := do
  let e ← certify req source root origin profile
  let optimized := Thunk.mk fun _ => do
    let (selected,_) ← source.reachableNamed root
    return (← req.prepare selected root).lowering
  Compiler.Rendered.Views.inspect e (Compiler.Rendered.Candidate.from optimized)

variable {result : Renderer.Optimization.Observation}
variable {source graph : Checked} {root : String} {policy : RunPolicy} {m final : Memory} {values : Slots}

theorem completed_path (path : Path source root graph) (orig : source.findProc? root = some q)
    (worker : graph.findProc? root = some t) (inputs : Inputs source.records q.decl values) :
    Completed source q policy values m result final ↔ Completed graph t policy values m result final := by
  cases path with
  | direct => cases Option.some.inj (orig.symm.trans worker); rfl
  | optimized h => exact Renderer.Optimization.completed_certificate h orig worker inputs

def WorkerReceipt (g : Checked) (q : CheckedProc) (vars : C.Views.Vars) (ok : Bool) (slots : C.Views.Slots)
    (result : Optimization.Observation) (m : Reference.Memory) :=
  ∃ s, Compiler.Optimization.observed q.decl.args.length (.returned ok s) = result ∧
    Typed.Parameters g.records q.decl (q.decl.liveOnExit ok) s ∧ Resident q.decl.args.length vars m s slots

theorem forReceipt (f : ViewC.Group.Member p texts) (st : FrameStore f.worker m s slots) :
    Resident f.proc.decl.args.length f.worker.vars m s slots := by
  have eq : f.proc.decl.args.length = f.worker.params.length := f.endpoint.arity
  rwa [eq]

theorem receive (f : ViewC.Group.Member p texts) (seen : Compiler.Optimization.observed f.proc.decl.args.length (.returned ok s) = obs)
    (typed : Typed.Parameters p.records f.proc.decl (f.proc.decl.liveOnExit ok) s)
    (store : Projection.Published f.worker m s c) : WorkerReceipt p f.proc f.worker.vars ok c obs m :=
  ⟨_,(Projection.observation (w := f.worker) f.endpoint.arity).trans seen,Projection.outputs (w := f.worker) f.endpoint.arity typed,
    forReceipt f store.resident⟩

abbrev Body := Compiler.Rendered.Views.Body

namespace Body
variable (a : Body source root sym u) {args out : C.Views.Slots}

abbrev represents (a : Body source root sym u) :=
  WorkerReceipt a.graph a.image.proc a.image.definition.worker.vars

structure Entry (a : Body source root sym u) (m : Reference.Memory) (args : Reference.Slots) (values : C.Views.Slots) : Prop where
  original : Inputs source.records a.original.decl args
  ranges : a.image.ranges args
  target : Inputs a.graph.records a.image.proc.decl args
  holds : Storage a.image.definition.worker.params.length m args values

theorem source_to_c (e : a.Entry m values args) (run : Completed source a.original policy values m result final) :
    ∃ fuel status slots, C.Views.Program.invoke u.definitions sym fuel args m.regions = .returned status slots final.regions ∧
      a.represents status slots result final ∧ Interleaving.Confined (footprint a.image.definition.worker.params args) m final := by
  obtain ⟨fuel,res,ran,seen⟩ := (completed_path a.path a.selected a.image.found e.original).mp run
  obtain ⟨res,ran,seen⟩ := (Group.sameResult a.fields a.image.found policy values m fuel).mp ⟨res,ran,seen⟩
  obtain ⟨_,typed⟩ := a.typed
  have agree := Group.validatedWith (policy := policy) a.image typed e.ranges e.target e.holds fuel
  rw [ran] at agree
  cases c : C.Views.Program.invoke u.definitions sym fuel args m.regions <;> rw [c] at agree
  case running => contradiction
  case undefined => contradiction
  case returned status slots heap =>
    obtain ⟨logical,_,reply,promised,rfl,held,edit⟩ := agree
    cases reply
    exact ⟨fuel,status,slots,c,receive a.image.top seen promised held,edit⟩

theorem c_to_source (e : a.Entry m values args) (policy : RunPolicy)
    (run : C.Views.Program.invoke u.definitions sym fuel args m.regions = .returned status out heap) :
    ∃ result final, Completed source a.original policy values m result final ∧
      heap = final.regions ∧ a.represents status out result final ∧ Interleaving.Confined (footprint a.image.definition.worker.params args) m final := by
  obtain ⟨_,typed⟩ := a.typed
  have agree := Group.validatedWith (policy := policy) a.image typed e.ranges e.target e.holds fuel
  rw [run] at agree
  obtain ⟨logical,final,ran,promised,rfl,held,edit⟩ := agree
  obtain ⟨_,src,seen⟩ := (Group.sameResult a.fields a.image.found policy values m fuel).mpr ⟨_,ran,rfl⟩
  exact ⟨_,final,(completed_path a.path a.selected a.image.found e.original).mpr ⟨fuel,_,src,seen⟩,
    rfl,receive a.image.top rfl promised held,edit⟩

theorem defined (e : a.Entry m values args) (policy : RunPolicy) (fuel : Nat) :
    C.Views.Program.invoke u.definitions sym fuel args m.regions ≠ .undefined := by
  obtain ⟨_,typed⟩ := a.typed
  have agree := Group.validatedWith (policy := policy) a.image typed e.ranges e.target e.holds fuel
  intro failed
  rw [failed] at agree
  exact agree

end Body
end ViveProofs.Renderer.Views

namespace Vive.Compiler.Rendered.Views.Body
export ViveProofs.Renderer.Views.Body (represents Entry source_to_c c_to_source defined)
end Vive.Compiler.Rendered.Views.Body
