-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Expansion.Budget
import ViveProofs.Cost.Inlining.Source

/-! A single source-level contract relates the final response to its finite discovery and recursive expansion traces, including every refusal. -/
namespace ViveProofs.Cost.Expansion

open Vive
open Vive.Source (Declaration Line)
open Vive.Surface.Export (Names)
open Vive.Surface.Export.Inlining
open Worklist (weight)

open Vive.Surface.Export (Input Graph choose Product produce)
open Vive.Surface.Export.Retained (discover)
open Inlining (plan physical retained ReadyPlan localDecl)
open Surface.CallPlan (Mode)
open Analysis.Worklist (Run)

abbrev History := Inlining.Trace

def Trail (i : Input) (g : Graph) (m : Mode) (named : Bool) (history : History) :=
  Run (Surface.Export.Retained.visit (plan i g m) i.entry named) [i.entry]
    (Surface.Export.Retained.seed i.entry) history (discover (plan i g m) i.entry named)

structure Execution (i : Input) (g : Graph) (m : Mode) (named : Bool) (t : Meter) (history : History) : Prop where
  outer : Trail i g m named history
  count : history.length ≤ g.decls.size
  once : (Inlining.order history).Nodup
  nested : Traced i g m named t
  limit : Limit i g m t

theorem Execution.unique (x : Execution i g m named t a) (y : Execution i g m named v b) : t = v ∧ a = b :=
  ⟨x.nested.unique y.nested,(x.outer.unique y.outer).1⟩

theorem source_run (p : Surface.Program.exportInputs src entries dir = .ok i) (graph : Surface.Export.buildGraph i = .ok g)
    (mode : Mode) (named : Bool) : ∃ costs history, Execution i g mode named costs history := by
  have prep := (Export.prepares i g).mp graph
  have prepared := Inlining.inputs p
  have bounds : Inlining.Intervals (plan i g mode) := prepared.ranges
  obtain ⟨t,nested,paid⟩ := metered prep prepared.indexed bounds named
  obtain ⟨hist,ordered,size⟩ := Inlining.discovery (plan i g mode) i.entry named (Inlining.installed prep)
  exact ⟨t,hist,ordered,size,(Inlining.attempts ordered).1,nested,paid⟩

theorem source_expand (built : Surface.Program.exportInputs src entries dir = .ok i) (graph : Surface.Export.buildGraph i = .ok g)
    (mode : Mode) (d : Declaration) (bindings ret s out) :
    expand (plan i g mode) d bindings ret s = out ↔ ∃ w, Eval (plan i g mode) d bindings ret s w out := by
  have prep := (Export.prepares i g).mp graph
  have inputs := Inlining.inputs built
  obtain ⟨_,_,prices⟩ := budget prep inputs.indexed mode
  exact result_iff prices inputs.ranges

theorem read_result (i : Input) (g : Graph) (mode : Mode) (sym : Option String)
    (graph : Surface.Export.buildGraph i = .ok g) (name : Export.Available i g sym) :
    produce i mode sym = (discover (plan i g mode) i.entry sym.isSome).map (Inlining.image i g mode sym) := by
  have output := (Export.allowed i g sym (Export.requested sym)).mpr ⟨name,rfl⟩
  simp only [produce, Graph.callable, bind_assoc, pure_bind]
  unfold Surface.Export.emitPlan
  simp only [graph,output,bind,Except.bind,pure,Except.pure]
  cases e : discover (plan i g mode) i.entry sym.isSome with
  | error msg => rfl
  | ok frames =>
    change Except.ok (Surface.Export.render (Export.requested sym)
      (Surface.Export.declarations i (Export.requested sym) sym.isSome frames (retained i g frames)) _ _) = .ok _
    rw [Inlining.final_order]; rfl

def Verdict (i : Input) (g : Graph) (m : Mode) (sym : Option String) (hist : History) : Except String Product → Prop
  | .ok out => ∃ parts, ReadyPlan i g m sym parts ∧ out = Inlining.image i g m sym parts ∧
      ∀ n, n ∈ Inlining.order hist ↔ Inlining.Follow (plan i g m) i.entry sym.isSome n
  | .error why => Inlining.Rejected (plan i g m) i.entry sym.isSome (Inlining.order hist) why

/-- If entry and symbol selection succeed, the precise traversal ends
    at the first rejecting frame or yields the complete product. -/
theorem source_attempt (built : Surface.Program.exportInputs src entries dir = .ok i)
    (graph : Surface.Export.buildGraph i = .ok g) (name : Export.Available i g sym) (mode : Mode) :
    ∃ meter history, Execution i g mode sym.isSome meter history ∧ Verdict i g mode sym history (produce i mode sym) := by
  obtain ⟨meter,history,cert⟩ := source_run built graph mode sym.isSome
  refine ⟨meter,history,cert,?_⟩
  have run := cert.outer
  unfold Trail at run
  rw [read_result i g mode sym graph name]
  cases e : discover (plan i g mode) i.entry sym.isSome with
  | error why => rw [e] at run; exact (Inlining.attempts run).2.2
  | ok frames => rw [e] at run; exact ⟨frames,e,rfl,(Inlining.attempts run).2.2⟩

end ViveProofs.Cost.Expansion
