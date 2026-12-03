-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Debug.Unit
import ViveProofs.Diagnostics.Specialization.Issued
import ViveProofs.Exports.Emission

/-! Trace the selected workers of an actual public native export back to the compiler input. -/
namespace ViveProofs.Diagnostics.Debug
open Vive.Core

namespace Export
open Native
open Vive.Compiler.Rendered (Request)

def tables (r : Request) (input : Checked) := PreparedTables.forExports input (r.symbols.length > 1)
def kernels (r : Request) (input : Checked) := ((tables r input).mapSuccess LinearByteFold.Analysis.ofWords).find?

/-- The stages used by one public export, with either single-root
    or shared table preparation, in its actual C translation unit. -/
structure Receipt (files : Vive.Source.Files) (input : Checked) (req : Request) (root : String) (product : Vive.C.Export) where
  declarations : Vive.Frontend.SourceDeclarations
  loaded : Vive.Frontend.fromFiles files = .ok declarations
  checked : Vive.Core.check declarations.program = .ok input
  graph : Checked
  symbols : List (ProcInstance × String)
  selected : input.reachableNamed root = .ok (graph,symbols)
  entry : Callable
  emission : Exports.Emission req input graph root entry product
  proc : CheckedProc
  resolved : graph.findProc? root = some proc
  lowered : req.lower graph root proc = .ok entry.lowering
  chosen : Option InlineRoot
  definition : entry.lowering.definitions chosen (tables req input) (kernels req input)
    [entry.wrapper.code] = .ok product.unit.definitions

theorem receive {r : Request} (compiled : Vive.Compiler.fromFiles files = .ok input) (made : r.emit input target = .ok output) :
    Nonempty (Receipt files input r target output) := by
  obtain ⟨src,loaded,checked⟩ := Specialization.frontend compiled
  obtain ⟨graph,syms,entry,selected,emitted⟩ := Exports.emission made
  have prep := emitted.prepared
  unfold Request.prepare Native.prepareCallable at prep
  obtain ⟨q,found,_⟩ := Result.bind_ok prep
  have resolved : graph.findProc? target = some q := by
    simp only [Native.lookupProc,←Checked.findProc?_eq] at found
    cases h : graph.findProc? target <;> rw [h] at found <;> cases found
    rfl
  obtain ⟨chosen,defs⟩ := emitted.definitions
  exact ⟨⟨src,loaded,checked,graph,syms,selected,entry,emitted,q,resolved,emitted.lowered resolved,chosen,defs⟩⟩

namespace Receipt
variable {files : Vive.Source.Files} {input : Checked} {req : Request} {root : String} {out : Vive.C.Export}
  (r : Receipt files input req root out)

def plan := r.entry.lowering.planWorkers ((tables req input).words r.entry.lowering.graph) (kernels req input)

private theorem initial : Lowering.prepare r.graph root (if req.embedded then embeddedPrefix req.symbol else "vv_")
    (req.binding.isNone && r.proc.decl.args.head?.any (fun s => s.live && s.ty == .owner))
    (admittedByteLoans := true) (policy := req.policy) (options := req.options.optimizer)
    (viewABI := req.abi) = .ok r.entry.lowering := r.lowered

theorem member (has : q ∈ r.entry.lowering.graph.procs) : ∃ w ∈ r.plan.workers, w.proc = q := by
  obtain ⟨w,m,same,_⟩ := Renderer.Selection.covered (words := (tables req input).words r.entry.lowering.graph) (kernels := kernels req input) r.initial has
  exact ⟨w,m,same⟩

theorem indexed (member : w ∈ r.plan.workers) : ContextCalls.Indexed r.graph w.proc :=
  Optimization.indexed r.initial member

theorem recorded (member : w ∈ r.plan.workers) : Specialization.Recorded r.declarations.program input root w.proc := by
  obtain ⟨base,original,id_,pc⟩ := r.indexed member
  have pos := Specialization.reachableNamed r.checked r.selected original
  exact pos.copy pc.width (by rw [id_]) (by rw [id_])

/-- Every explicit fault in the final optimizer graph, prior to the
    renderer selecting alternatives, has the authored command from
    its initial snapshot and module. -/
theorem fault {pc : Nat} (member : w ∈ r.plan.workers) (hit : w.proc.code[pc]? = some .fault) :
    Nonempty (Specialization.Source files input root w.proc.decl pc) := by
  obtain ⟨base,original,renamed,positions⟩ := r.indexed member
  obtain ⟨cmd⟩ := Specialization.reachable_fault r.checked r.selected original (positions.fault hit)
  have hdr : Clone.Header base.decl w.proc.decl := by rw [renamed]; exact ⟨rfl,rfl,rfl⟩
  exact (cmd.move hdr (by rw [renamed])).sourceOf r.loaded

theorem worker (member : w ∈ r.plan.workers) (enabled : req.options.optimizer.debugInfo = some info) :
    ∃ sig sites, (w,sig) ∈ workerPrototypes r.plan.workers r.chosen ∧
      (Parallel.gates w.proc).mapM (Parallel.site w.proc) = .ok sites ∧
      Emission.Output info w w.proc.decl.location w.proc.decl.body r.plan.read sig sites out.code := by
  exact Unit.emitted r.definition member (Optimization.debugInfo r.initial enabled)

end Receipt
end Export

end ViveProofs.Diagnostics.Debug
