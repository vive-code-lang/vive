-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.CallHistory

/-! At an actual window call, its parent and both coordinates are
    those of the lexical call. Each coordinate has an evaluation
    prefix ending before the next begins, even when staging reuses
    a value from an earlier coordinate. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Reference
open Frame.Order (Actual Reached Projected Visit Event)
variable {src : Frame.Source} {ctx : Selection.Context} {graph : Core.Checked} {name : String} {q : CheckedProc}
  {start slots : Slots}

namespace Windows

abbrev Prior := Nat → Visit

def Snapshot.valueAt (seen : Prior) (b : Snapshot) := readArg (seen b.ready).slots b.value

def Binding.request (seen : Prior) (b : Binding) := (b.view.position,b.start.valueAt seen,b.count.valueAt seen)

def History (p : Frame.Order.Program) (q : CheckedProc) (policy : RunPolicy) (start slots : Slots)
    (events : List Event) (seen : Prior) (xs : List Binding) :=
  (samples xs).Pairwise (fun a b => (seen a.ready).events <+: (seen b.first).events) ∧
    ∀ b ∈ xs, b.start.Reads p q policy start slots events seen ∧ b.count.Reads p q policy start slots events seen

theorem Layout.syntax {plan : Plan} (shape : Layout plan src p q inv xs) :
    plan.operation.windows? = some plan.args.written ∧
      xs.map (View.written ∘ Binding.view) = plan.args.written.filterMap written? := by
  refine ⟨plan.origin,?_⟩
  rw [←List.map_map,shape.2.1,Rows.original]

theorem Layout.sample {plan : Plan} (shape : Layout plan src p q inv xs) (mem : r ∈ samples xs) :
    Snapshot.Valid r p q inv.pc := by
  obtain ⟨b,key,part⟩ := List.mem_flatMap.mp mem
  rcases List.mem_cons.mp part with rfl | tail_
  · exact (shape.2.2.2.2.2 b key).2.2.2.2.1
  · cases List.mem_singleton.mp tail_
    exact (shape.2.2.2.2.2 b key).2.2.2.2.2

theorem Layout.history {plan : Plan} (shape : Layout plan src p q inv xs)
    (size : start.size = q.decl.slots.length) (visit : Projected p q policy start inv.pc slots events) :
    ∃ seen, History p q policy start slots events seen xs := by
  obtain ⟨seen,all⟩ := visit.points
  rw [size] at all
  refine ⟨seen,?_,?_⟩
  · exact List.Pairwise.imp_of_mem (fun {_ _} a b h => (shape.sample a).ordered (shape.sample b) all h) shape.2.2.2.2.1
  · intro x member
    obtain ⟨_,_,_,_,a,b⟩ := shape.2.2.2.2.2 _ member
    exact ⟨a.read size all,b.read size all⟩

theorem History.request {xs : List Binding} (trace : History p q policy start slots log seen xs) (mem : x ∈ xs) :
    x.request seen = windowRead slots x.window := by
  obtain ⟨a,b⟩ := trace.2 _ mem
  unfold Binding.request Snapshot.valueAt windowRead Binding.window
  rw [a.2.2.2.2,b.2.2.2.2]

structure Invocation (plan : Plan) (src : Frame.Source) (p : Frame.Order.Program) (q : CheckedProc)
    (inv : Framed.Invocation) (name : String) (ts : List Ty) (args : List Nat) (ws : List CallWindow)
    (policy : RunPolicy) (start slots : Slots) (log : List Event) (xs : List Binding) (seen : Prior) : Prop where
  layout : Layout plan src p q inv xs
  applies : inv.Applied p.context slots name ts args ws
  history : History p q policy start slots log seen xs

theorem Invocation.requests (call : Invocation plan src p q inv name ts args ws policy start slots log xs seen) :
    xs.map (Binding.request seen) = ws.map (windowRead slots) := by
  rw [←call.applies.2.2.2.1,←call.layout.2.2.1,List.map_map]
  exact List.map_congr_left fun _ h => call.history.request h

end Windows

theorem Body.Properties.windows_at {b : Body src ctx graph q} (checked : b.Properties)
    (plan : readProgram src q.decl.origin = .ok prog) (size : start.size = q.decl.slots.length)
    (visit : Actual graph q policy start pc slots events) (call : q.code[pc]? = some (.step (.call name ts args ws) y n)) :
    ∃ i, Reached (Frame.Expansion.source b) q i pc ∧
      ∀ written ∈ prog.windows.toList, ∀ inv, written.call b.script = .ok inv → inv.pc = i →
        ∃ xs seen, Windows.Invocation written src (Frame.Expansion.source b) q inv name ts args ws policy start slots events xs seen := by
  obtain ⟨i,at_,pred,apply_⟩ := b.applied size visit call
  refine ⟨i,at_,?_⟩
  intro site mem inv found pos
  obtain ⟨_,rows,here,layout⟩ := checked.windows prog plan site mem
  cases Except.ok.inj (here.symm.trans found)
  subst i
  obtain ⟨seen,read_⟩ := layout.history size pred
  exact ⟨rows,seen,layout,apply_ inv (site.form found) rfl,read_⟩

end Vive.Compiler.Correspondence.Framed
