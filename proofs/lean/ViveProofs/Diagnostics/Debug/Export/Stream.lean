-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Debug.Export.Receipt
import Vive.Core.Reference.ParallelReturn

/-! The source positions of the final C export, including a literal command for each reachable fault. -/
namespace ViveProofs.Diagnostics.Debug
open Vive.Core

namespace Export
open Native Definition
open Optimizer.Workers (SelectedFrame)
open Vive.Compiler.Rendered (Request)

variable {files : Vive.Source.Files} {input : Checked} {req : Request} {root : String} {out : Vive.C.Export}
  {mode : Selector} {r : Receipt files input req root out mode} {w : WorkerPlan} {info : DebugInfo}

/-- The ordinary instruction stream actually selected by a callable
    export, with every variant's position in the final C text. -/
structure Stream (r : Receipt files input req root out mode) (w : WorkerPlan) (info : DebugInfo) where
  member : w ∈ r.plan.workers
  sites : List Parallel.Site
  regions : (Parallel.gates w.proc).mapM (Parallel.site w.proc) = .ok sites
  code : List (Instr × Nat)
  selected : w.proc.reachable = .ok code
  plans : List (List Nat)
  cleanup : (adjusted w).toEmitter.cleanups code = .ok plans
  variants : ∀ frame ∈ w.bodies, Produces (adjusted w) r.plan.read code sites plans frame out.code ∧
    Emission.Indexed w frame w.proc.decl.body info code sites plans out.code

theorem Receipt.stream (r : Receipt files input req root out mode) (member : w ∈ r.plan.workers)
    (enabled : req.options.optimizer.debugInfo = some info) (stepping : info.stepping)
    (normal : w.proc.decl.nativeLeaf = none) : Nonempty (Stream r w info) := by
  obtain ⟨_,sites,_,regions,route⟩ := r.worker member enabled
  cases route with
  | leaf foreign => simp [normal] at foreign
  | resident _ off => simp [stepping] at off
  | blocks _ _ code plans selected cleanup variants =>
    exact ⟨⟨member,sites,regions,code,selected,plans,cleanup,variants⟩⟩

namespace Stream
variable (s : Stream r w info) {frame : SelectedFrame w.proc w.storedWords}

def emitter (w : WorkerPlan) (f : SelectedFrame w.proc w.storedWords) := variantFrame f.variant (adjusted w).toEmitter

def shows (f : SelectedFrame w.proc w.storedWords) (pc : Nat) (position : String × Nat) :=
  readDirective (Blocks.marker (emitter w f) pc) = some position ∧
    Worker.Located (emitter w f) s.code s.sites s.plans f pc out.code

theorem issued (retained : (op,pc) ∈ s.code) : w.proc.code[pc]? = some op :=
  ((CheckedProc.reachable_iff s.selected).mp retained).2.2

theorem showRow (belongs : frame ∈ w.bodies) (retained : (op,pc) ∈ s.code)
    (outside : Blocks.covered s.sites pc = false) (line : w.proc.decl.body[pc]? = some row) :
    s.shows frame pc (destination info row.location) := by
  obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp line
  have output := (s.variants frame belongs).2 retained outside
  rwa [getElem!_pos w.proc.decl.body pc bound] at output

/-- A selected PC outside the private calls of a parallel launch
    carries a marker for its original position in the final export. -/
theorem position (belongs : frame ∈ w.bodies) (retained : (op,pc) ∈ s.code)
    (outside : Blocks.covered s.sites pc = false) :
    ∃ row, w.proc.decl.body[pc]? = some row ∧ Specialization.Point r.declarations.program input root row.location ∧
      s.shows frame pc (destination info row.location) := by
  obtain ⟨row,at_,src⟩ := (r.recorded s.member).pc (s.issued retained)
  exact ⟨row,at_,src,s.showRow belongs retained outside at_⟩

theorem covered {pc : Nat} (h : Blocks.covered s.sites pc) :
    ∃ name ts args y n, w.proc.code[pc]? = some (.step (.call name ts args []) y n) := by
  obtain ⟨site,mem,owns⟩ := List.any_eq_true.mp h
  obtain ⟨gate,_,parse⟩ := Result.mapM_produced s.regions mem
  obtain ⟨_,_,⟨_,left⟩,⟨_,right,no⟩⟩ := Reference.ParallelReturn.site_calls _ _ _ parse
  simp only [Parallel.Site.inside,Bool.or_eq_true,beq_iff_eq] at owns
  rcases owns with (rfl|rfl)|rfl <;> exact ⟨_,_,_,_,_,by assumption⟩

theorem outside (retained : (.fault,pc) ∈ s.code) : Blocks.covered s.sites pc = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_,_,_,_,_,hit⟩ := s.covered h
  rw [s.issued retained] at hit
  cases Option.some.inj hit

/-- A fault always has a separate emitted block. Its PC cannot be
    one of the private call PCs merged into a parallel gate. -/
theorem fault (belongs : frame ∈ w.bodies) (retained : (.fault,pc) ∈ s.code) :
    ∃ src : Specialization.Source files input root w.proc.decl pc,
      s.shows frame pc (destination info src.site.line.location) := by
  obtain ⟨src⟩ := r.fault s.member (s.issued retained)
  refine ⟨src,?_⟩
  rw [src.site.location]
  exact s.showRow belongs retained (s.outside retained) src.site.outputRow

def Marker (f : SelectedFrame w.proc w.storedWords) (src : Specialization.Source files input root w.proc.decl pc) :=
  ∃ loc : Captured.Literal src.capture.path src.capture.text src.site.line,
    loc.declared w.proc.decl.sourceName ∧ s.shows f pc (info.sourcePath src.capture.path,loc.instruction.original.number)

theorem physical (src : Specialization.Source files input root w.proc.decl pc)
    (published : s.shows frame pc (destination info src.site.line.location))
    (origin : Captured.Textual src.capture.snapshot src.capture.path src.capture.text) : s.Marker frame src := by
  obtain ⟨loc,name,addr⟩ := src.literal origin
  have pos : 0 < loc.instruction.original.number := Nat.lt_of_le_of_lt (Nat.zero_le _) loc.inside.1
  rw [src.site.location,addr,destination_source _ _ pos] at published
  exact ⟨loc,name,published⟩

/-- The marker of an emitted fault names the original document
    and exact physical fault line, with all target alternatives
    located at the same PC in the actual returned C text. -/
theorem literal (belongs : frame ∈ w.bodies) (retained : (.fault,pc) ∈ s.code)
    (own : ¬Nonempty (Specialization.Dependency input root)) (format : Captured.Textual.all files) :
    ∃ src : Specialization.Source files input root w.proc.decl pc, src.capture.snapshot = files ∧
      ∃ loc : Captured.Literal src.capture.path src.capture.text src.site.line,
        loc.declared w.proc.decl.sourceName ∧ s.shows frame pc (info.sourcePath src.capture.path,loc.instruction.original.number) := by
  obtain ⟨src,published⟩ := s.fault belongs retained
  have same := src.required.resolve_right fun h => own h.2
  have ordinary : Captured.Textual.all src.capture.snapshot := same.symm ▸ format
  exact ⟨src,same,s.physical src published (ordinary _ _ (List.mem_of_getElem? src.capture.captured))⟩

end Stream

def Receipt.Streams (r : Receipt files input req root out mode) (info : DebugInfo) : Prop :=
  ∀ q ∈ r.entry.lowering.graph.procs, q.decl.nativeLeaf = none →
    ∃ w ∈ r.plan.workers, w.proc = q ∧ Nonempty (Stream r w info)

theorem Receipt.streams (r : Receipt files input req root out mode)
    (enabled : req.options.optimizer.debugInfo = some info) (stepping : info.stepping) : r.Streams info := by
  intro q member normal
  obtain ⟨w,m,rfl⟩ := r.member member
  exact ⟨w,m,rfl,r.stream m enabled stepping normal⟩

/-- From the file compiler and the public exporter, recover an
    actual stream for every ordinary optimized worker in stepping
    mode. Its methods locate each explicit fault in the final C. -/
theorem compiled (checked : Vive.Compiler.fromFiles files = .ok input) (made : req.emit input root = .ok out)
    (enabled : req.options.optimizer.debugInfo = some info) (stepping : info.stepping) :
    ∃ r : Receipt files input req root out, r.Streams info := by
  obtain ⟨r⟩ := receive checked made
  exact ⟨r,r.streams enabled stepping⟩

theorem direct (checked : Vive.Compiler.fromFiles files = .ok input)
    (made : renderExport input root symbol trusted placement policy options = .ok out)
    (enabled : options.debugInfo = some info) (stepping : info.stepping) :
    ∃ r : Receipt files input (single symbol trusted placement policy options) root out .direct, r.Streams info := by
  obtain ⟨r⟩ := receive_single checked made
  exact ⟨r,r.streams enabled stepping⟩

end Export

end ViveProofs.Diagnostics.Debug
