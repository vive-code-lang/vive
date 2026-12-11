-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Check
import ViveProofs.Cost.Admission
import ViveProofs.Cost.Liveness.Issued

/-! Bound the source flow checks that constructed the issued graph.
    The caller can compute the bounds from the final procedure alone.
    Each raw body processed by the compiler also has a bound when its
    slot checks reject it. -/
namespace ViveProofs.Cost.Admission

open Vive.Core
open Vive.Core.Admission (Origin Body)
open Vive.Core.Check.Flow
open Vive.Analysis.Worklist (Run)

/-- Local bodies are resolved after declaration checking. This covers
    a flow call before its success or rejection is known. -/
theorem candidate (checked : Check.checkDeclarations p (some locals) concrete = .ok records)
    (found : .ok b ∈ (Vive.Core.Admission.prepareBodies p locals scope methods imports).resolved)
    (leaf : b.decl.nativeLeaf.isNone) (normal : b.decl.isMethod = false) :
    let batch := Vive.Core.Admission.prepareBodies p locals scope methods imports
    Reports p b.input b.code batch.withoutErr (batch.plan b) :=
  flow _ _ _ _ _ ((ControlFlow.prepared_worker checked found).body leaf normal).toGraph

private theorem preserved {o : Origin} (frame : o.Frame q b) (fee : Nat → Nat) :
    Worklist.weight (fun i => fee (targets q.code i).length) (List.range q.code.size) =
      Worklist.weight (fun i => fee (targets b.code i).length) (List.range b.code.size) := by
  rw [ControlFlow.same_count frame]
  unfold Worklist.weight
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  unfold targets
  rw [ControlFlow.same_edges frame i (List.mem_range.mp hi)]

theorem same_graph_cost {o : Origin} (frame : o.Frame q b) :
    total q.code = total b.code ∧ growth q.code = growth b.code :=
  ⟨preserved frame id,preserved frame (·-1)⟩

private theorem same_registrations {o : Origin} (frame : o.Frame q b) :
    incoming q.code = incoming b.code := by
  unfold incoming
  rw [ControlFlow.same_count frame]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  rw [registered_eq,registered_eq,ControlFlow.same_edges frame _ (List.mem_range.mp hi)]
  split <;> try rfl
  rename_i yes no _
  obtain ⟨r,lookup⟩ := frame.reads no
  rw [lookup]
  cases b.code[no]? with
  | none => rfl
  | some ins => cases ins <;> rfl

theorem same_joins {o : Origin} (frame : o.Frame q b) : joins q.code = joins b.code := by
  unfold joins
  rw [ControlFlow.same_count frame]
  apply List.countP_congr
  intro i hi
  have here := List.mem_range.mp hi
  have bound : i < q.code.size := (ControlFlow.same_count frame).symm ▸ here
  rw [predecessor_count _ _ here,predecessor_count _ _ bound,same_registrations frame]

private theorem same_capacity {xs ys : List Slot} (same : xs.map ControlFlow.slotKind = ys.map ControlFlow.slotKind) :
    capacity xs = capacity ys := by
  have count : xs.length = ys.length := by simpa using congrArg List.length same
  let cost := fun (x : Ty × Bool) => if x.1.isLoan then ys.length+3 else if x.2 then 2 else 1
  have bound := congrArg (Worklist.weight cost) same
  simp only [Worklist.weight,List.map_map,Function.comp_def,ControlFlow.slotKind,cost] at bound
  unfold capacity
  rw [count]
  exact congrArg (·+1) bound

def visits (q : CheckedProc) := 1 + capacity q.decl.slots * total q.code
def pending (q : CheckedProc) := 1 + capacity q.decl.slots * growth q.code

/-- This derivation follows the visitor which supplied the cleanup,
    occupancy and forget obligations on the returned procedure. -/
def History (o : Origin) (q : CheckedProc) (b : Body) :=
  let d := b.input
  let c := setup o.source d b.code d.slots.toArray o.batch.withoutErr (o.batch.plan b) false
  let summary := capture d.args.length b.code (conditions d)
  ∃ entry rows history, d.slots.toArray.mapM (Check.entrySlot d) = .ok entry ∧
    Run (visit c summary) [initial c entry] (empty b.code.size) history (.ok rows) ∧
    report d rows.2 = (q.cleanup,q.occupancy,q.implicitForgets) ∧
    history.length ≤ visits q ∧ (∀ f ∈ history, f.rest.length + 1 ≤ pending q) ∧
      Workspace q.code.size q.decl.slots.length (joins q.code) (pending q) history (.ok rows)

private theorem observed {o : Origin} (frame : o.Frame q b) (valid : ControlFlow.Graph b.code)
    (kinds : q.decl.slots.map ControlFlow.slotKind = b.input.slots.map ControlFlow.slotKind) (leaf : q.decl.nativeLeaf.isNone)
    (normal : q.decl.isMethod = false) : History o q b := by
  obtain ⟨rows,read,masks⟩ := Check.flow_iff.mp (frame.flow leaf normal)
  obtain ⟨entry,_,start,_⟩ := walkStates_iff.mp read
  have work := resolved o.source b.input b.code o.batch.withoutErr (o.batch.plan b)
    (capture b.input.args.length b.code (conditions b.input)) false valid.entry (fun i hi => (valid.get i hi).successors)
  unfold Accounted Bounded at work
  rw [start,read] at work
  obtain ⟨history,run,time,space,workspace⟩ := work
  have width := same_capacity kinds
  refine ⟨entry,rows,history,start,run,masks,?_,?_,?_⟩
  · simpa only [visits,width,(same_graph_cost frame).1,setup,List.toList_toArray] using time
  · simpa only [pending,width,(same_graph_cost frame).2,setup,List.toList_toArray] using space
  · have size : q.decl.slots.length = b.input.slots.length := by simpa using congrArg List.length kinds
    rw [retained_count] at workspace
    simpa only [pending,ControlFlow.same_count frame,size,same_joins frame,width,(same_graph_cost frame).2,
      Bool.false_eq_true,if_false,setup,List.toList_toArray,List.size_toArray] using workspace

def CheckedBody (o : Origin) (q : CheckedProc) :=
  ControlFlow.Aligned q.decl q.code ∧ ∃ d ∈ o.source.procs, ∃ b, Vive.Core.Admission.resolveBody o.source o.scope o.raw.methods d = .ok b ∧
    o.Frame q (o.candidate b) ∧ History o q (o.candidate b) ∧ Liveness.Issued o q b

theorem produced {o : Origin} (accepted : o.Produces p concrete excluded out)
    (mem : q ∈ out.procs) (leaf : q.decl.nativeLeaf.isNone) (normal : q.decl.isMethod = false) :
    CheckedBody o q := by
  obtain ⟨d,here,b,run,frame⟩ := accepted.frame mem
  obtain ⟨noLeaf,body⟩ := ControlFlow.same_header frame leaf normal
  have valid := (ControlFlow.candidate accepted here run).body noLeaf body
  exact ⟨ControlFlow.aligned_frame frame valid,d,here,b,run,frame,
    observed frame valid.toGraph (ControlFlow.frame_slots frame) leaf normal,
    Liveness.issued accepted here run frame⟩

def Issued (p : Program) (concrete : Bool) (excluded : Std.HashSet String) (out : Checked) :=
  ∃ o : Origin, o.Produces p concrete excluded out ∧
    ∀ q ∈ out.procs, q.decl.nativeLeaf.isNone → q.decl.isMethod = false → CheckedBody o q

/-- The ordinary production check supplied each executable procedure
    with masks from a bounded worklist. All bounds use the widths and
    control edges of the final issued graph. -/
theorem checked (ok : Vive.Core.check p = .ok out) : Issued p false {} out := by
  obtain ⟨origin,found⟩ := check_bodies ok
  exact ⟨origin,found,fun _ h => produced found h⟩

theorem rechecked {image : KeyLower.ConcreteImage} (ok : image.recheck = .ok out) :
    Issued image.program true image.excludedFaults out := by
  obtain ⟨origin,found⟩ := image.recheck_bodies ok
  exact ⟨origin,found,fun _ h => produced found h⟩

theorem fromSource (ok : Vive.Compiler.fromSource text = .ok out) :
    ∃ parsed declarations, Vive.Source.parse text = .ok parsed ∧
      Vive.Frontend.declarations [parsed] = .ok declarations ∧ Issued declarations.program false {} out := by
  obtain ⟨source,parse,rest⟩ := Result.bind_ok ok
  obtain ⟨decl,read,done⟩ := Result.bind_ok rest
  exact ⟨source,decl,parse,read,checked done⟩

theorem fromFiles (ok : Vive.Compiler.fromFiles files configure = .ok out) :
    ∃ modules declarations input, files.modules = .ok modules ∧ Vive.Frontend.declarations modules = .ok declarations ∧
      configure declarations.program = .ok input ∧ Issued input false {} out := by
  obtain ⟨modules,parse,rest⟩ := Result.bind_ok ok
  obtain ⟨decl,read,rest⟩ := Result.bind_ok rest
  obtain ⟨input,bound,done⟩ := Result.bind_ok rest
  exact ⟨modules,decl,input,parse,read,bound,checked done⟩

end ViveProofs.Cost.Admission
