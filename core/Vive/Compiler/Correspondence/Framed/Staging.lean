-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Phases
import Vive.Compiler.Correspondence.Framed.CallLocations

/-! Each operand has a beginning and a ready point in the lexical
    program, including aggregate and effectful arguments. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Reference
open Frame.Order (Phase Phases)

def labelPosition (s : Frame.Script) (key : String) := (Capture.lookup s key).toOption.getD 0

private theorem positioned {s : Frame.Script} (h : (Capture.lookup s key).isOk = true) :
    Capture.lookup s key = .ok (labelPosition s key) := by
  cases l : Capture.lookup s key <;> simp [labelPosition,l,Except.toOption,Except.isOk,Except.toBool] at *

def NamedInput.phase (x : NamedInput) (s : Frame.Script) : Phase :=
  ⟨labelPosition s x.first,labelPosition s x.ready⟩

abbrev NamedInput.Scoped (x : NamedInput) (s : Frame.Script) :=
  (Capture.lookup s x.first).isOk = true ∧ (Capture.lookup s x.ready).isOk = true ∧
    x.read?.all (fun r => decide ((x.phase s).first ≤ labelPosition s r.first ∧ labelPosition s r.first ≤ (x.phase s).ready)) = true

theorem NamedInput.Scoped.located {x : NamedInput} (h : x.Scoped s) :
    Capture.lookup s x.first = .ok (x.phase s).first ∧ Capture.lookup s x.ready = .ok (x.phase s).ready ∧
      ∀ r, x.read? = some r → (x.phase s).first ≤ labelPosition s r.first ∧ labelPosition s r.first ≤ (x.phase s).ready := by
  refine ⟨positioned h.1,positioned h.2.1,?_⟩
  intro r present
  simpa [present] using h.2.2

namespace InvocationPlan

def stages (plan : InvocationPlan) (s : Frame.Script) (call : Nat) : Phases :=
  ⟨plan.arguments.evaluationOrder.map (·.phase s),call⟩

abbrev Located (plan : InvocationPlan) (s : Frame.Script) := ∀ x ∈ plan.arguments.inputs, x.Scoped s

abbrev InSequence (plan : InvocationPlan) (p : Frame.Order.Program) (inv : Invocation) :=
  plan.Located p.script ∧ (plan.stages p.script inv.pc).Valid p

instance {plan : InvocationPlan} : Decidable (plan.InSequence p inv) := by unfold InSequence; infer_instance

abbrev Staged (plan : InvocationPlan) (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (policy : RunPolicy) (start out : Slots) (log : List Frame.Order.Event) (seen : Nat → Frame.Order.Visit) :=
  plan.Located p.script ∧ (plan.stages p.script inv.pc).Samples p q policy start out log seen

theorem Staged.order {plan : InvocationPlan} (h : plan.Staged p q inv policy start out log seen) :
    plan.arguments.evaluationOrder.Pairwise (fun a b => (seen (a.phase p.script).ready).events <+: (seen (b.phase p.script).first).events) := by
  have indices := List.pairwise_map.mp h.2.ordered.2.2
  apply List.Pairwise.imp_of_mem _ indices
  intro x y hx hy le
  apply h.2.before _ _ _ _ le
  · exact Phases.Marker.ready (List.mem_map_of_mem hx)
  · exact Phases.Marker.first (List.mem_map_of_mem hy)

def Occurs (s : Frame.Script) (label : String) (p : Frame.Order.Program) (q : CheckedProc) (policy : RunPolicy)
    (start out : Slots) (log : List Frame.Order.Event) (pc : Nat) (seen : Nat → Frame.Order.Visit)
    (trail : Frame.Order.Trail) :=
  let place := labelPosition s label
  Capture.lookup s label = .ok place ∧
    Frame.Order.Projected p q policy start place (seen place).slots (seen place).events ∧
    (seen place).events <+: log ∧ (place,seen place) ∈ (pc,Frame.Order.Visit.mk out log)::trail ∧
    (pc :: trail.map Prod.fst).count place = 1

/-- In the current evaluation, each input begins once and becomes
    ready once. The frames at these points are actual visits before
    the corresponding lexical instructions. -/
theorem Staged.visits {plan : InvocationPlan} (h : plan.Staged p q inv policy start out log seen) :
    ∃ trail, Frame.Order.Segment p q policy start (plan.stages p.script inv.pc).start inv.pc out log trail ∧
      ∀ x ∈ plan.arguments.inputs,
        Occurs p.script x.first p q policy start out log inv.pc seen trail ∧
        Occurs p.script x.ready p q policy start out log inv.pc seen trail ∧
        (seen (x.phase p.script).first).events <+: (seen (x.phase p.script).ready).events := by
  obtain ⟨t,path,marked⟩ := h.2.once
  let phases := plan.stages p.script inv.pc
  have helper (label) (site : Capture.lookup p.script label = .ok (labelPosition p.script label))
      (point : phases.Marker (labelPosition p.script label)) :
      Occurs p.script label p q policy start out log inv.pc seen t := by
    obtain ⟨actual,before⟩ := h.2.at_ _ point
    have at_ := marked _ point
    exact ⟨site,actual,before,at_,path.count at_⟩
  refine ⟨t,path,?_⟩
  intro x member
  have at_ : x.phase p.script ∈ phases.list := List.mem_map_of_mem (Arguments.mem_evaluationOrder.mpr member)
  obtain ⟨a,b,_⟩ := (h.1 _ member).located
  have first := Phases.Marker.first at_
  have ready := Phases.Marker.ready at_
  exact ⟨helper _ a first,helper _ b ready,h.2.before _ _ first ready (h.2.ordered.2.1 _ at_).2.1⟩

def Prefix (plan : InvocationPlan) (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (policy : RunPolicy) (start out : Slots) (log : List Frame.Order.Event) (pc : Nat) :=
  ∃ trail, Frame.Order.Segment p q policy start (plan.stages p.script inv.pc).start pc out log trail ∧
    let visits := pc :: trail.map Prod.fst
    ∀ x ∈ plan.arguments.inputs,
      (visits.count (x.phase p.script).first = if (x.phase p.script).first ≤ pc then 1 else 0) ∧
      (visits.count (x.phase p.script).ready = if (x.phase p.script).ready ≤ pc then 1 else 0)

theorem InSequence.prefix {plan : InvocationPlan} (ordered : plan.InSequence p inv)
    (past : Frame.Order.Projected p q policy start pc slots log)
    (active : Frame.Order.Within (plan.stages p.script inv.pc).start inv.pc pc) :
    plan.Prefix p q inv policy start slots log pc := by
  obtain ⟨trail,path,counts⟩ := ordered.2.visited past active
  refine ⟨trail,path,?_⟩
  dsimp only
  intro x mem
  have part : x.phase p.script ∈ (plan.stages p.script inv.pc).list := List.mem_map_of_mem (Arguments.mem_evaluationOrder.mpr mem)
  exact ⟨counts _ (Phases.Marker.first part),counts _ (Phases.Marker.ready part)⟩

end InvocationPlan
end Vive.Compiler.Correspondence.Framed
