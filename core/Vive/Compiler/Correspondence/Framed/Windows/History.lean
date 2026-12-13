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

def Binding.request (seen : Prior) (b : Binding) := (b.view.position,b.start.valueAt seen,b.count.valueAt seen,b.stride)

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
    exact (shape.2.2.2.2.2 b key).2.2.2.2.2.1

private theorem Layout.historyAt {plan : Plan} (shape : Layout plan src p q inv xs)
    (size : start.size = q.decl.slots.length) (all : Capture.Record p q policy start slots events inv.pc seen) :
    History p q policy start slots events seen xs := by
  refine ⟨?_,?_⟩
  · exact List.Pairwise.imp_of_mem (fun {_ _} a b h => (shape.sample a).ordered (shape.sample b) all h) shape.2.2.2.2.1
  · intro x member
    obtain ⟨_,_,_,_,a,b,_⟩ := shape.2.2.2.2.2 _ member
    exact ⟨a.read size all,b.read size all⟩

theorem Layout.history {plan : Plan} (shape : Layout plan src p q inv xs)
    (size : start.size = q.decl.slots.length) (visit : Projected p q policy start inv.pc slots events) :
    ∃ seen, History p q policy start slots events seen xs := by
  obtain ⟨seen,all⟩ := visit.points
  rw [size] at all
  exact ⟨seen,shape.historyAt size all⟩

/-- One segment from the current window evaluation to the call.
    Departed lexical positions are in reverse execution order. The
    endpoint is the frame after all coordinate evaluations. -/
def Once (xs : List Binding) (p : Frame.Order.Program) (q : CheckedProc) (policy : RunPolicy) (start : Slots)
    (pc : Nat) (slots : Slots) (events : List Event) (seen : Prior) :=
  ∃ trail, Frame.Order.Segment p q policy start (beginAt xs pc) pc slots events trail ∧
    (pc :: trail.map Prod.fst).Nodup ∧
    let visits := (pc,Visit.mk slots events)::trail
    ∀ c ∈ samples xs, (c.first,seen c.first) ∈ visits ∧ (c.ready,seen c.ready) ∈ visits

theorem Layout.once {plan : Plan} (shape : Layout plan src p q inv xs) (seq_ : Sequence xs p inv.pc)
    (size : start.size = q.decl.slots.length) (visit : Projected p q policy start inv.pc slots events) :
    ∃ seen, History p q policy start slots events seen xs ∧ Once xs p q policy start inv.pc slots events seen := by
  obtain ⟨trail,path⟩ := seq_.2.1.segment visit ⟨seq_.1,Nat.le_refl _⟩
  obtain ⟨seen,lookup,member⟩ := path.recording
  rw [size] at lookup member
  refine ⟨seen,shape.historyAt size lookup,trail,path,path.once,?_⟩
  dsimp only
  intro c key
  have valid := shape.sample key
  have early := seq_.2.2 c key
  have a := valid.2.1
  have b := valid.2.2.1
  exact ⟨member _ a.point early ⟨a.le,Nat.le_refl _⟩,
    member _ b.point (Nat.le_trans early valid.1) ⟨b.le,Nat.le_refl _⟩⟩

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
  once : Once xs p q policy start inv.pc slots log seen

/-- Each coordinate's first and ready positions occur exactly
    once in the current segment of lexical instruction visits. -/
theorem Invocation.counts (call : Invocation plan src p q inv name ts args ws policy start slots log xs seen) :
    ∃ trail, Frame.Order.Segment p q policy start (beginAt xs inv.pc) inv.pc slots log trail ∧
      let positions_ := inv.pc :: trail.map Prod.fst
      ∀ c ∈ samples xs, positions_.count c.first = 1 ∧ positions_.count c.ready = 1 := by
  obtain ⟨trail,seg,_,at_⟩ := call.once
  exact ⟨trail,seg,fun _ mem => ⟨seg.count (at_ _ mem).1,seg.count (at_ _ mem).2⟩⟩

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
  obtain ⟨_,rows,here,layout,seq_⟩ := checked.windows prog plan site mem
  cases Except.ok.inj (here.symm.trans found)
  subst i
  obtain ⟨seen,read_,once⟩ := layout.once seq_ size pred
  exact ⟨rows,seen,layout,apply_ inv (site.form found) rfl,read_,once⟩

end Vive.Compiler.Correspondence.Framed
