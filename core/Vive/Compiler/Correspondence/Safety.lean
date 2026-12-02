-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Whole
import Vive.Core.Reference.Provider
import Vive.Core.Reference.Interleaving.Lifetime
import Vive.Core.Reference.Interleaving.UnwindProof
import Vive.Core.Reference.FrameOccupancy.Arena.Visits

/-! Transport execution invariants to the typed source program. Keep
    ordinary provider execution distinct from an interleaved schedule. -/
namespace Vive.Compiler.Correspondence
open Core Reference FrameOccupancy
open Reference.Ownership (Asset Balance Accounted remaining)
open Reference.Interleaving (Hosted.Forest Hosted.Began)

namespace Whole
variable {v : Selection.Validation src linked graph named root}

/-- Both an ordinary return and a fault of the interpreted program
    account for the resources of the implementation. Fault text may differ. -/
theorem Certificate.safe (cert : Certificate catalog v)
    (source : cert.meaning.findProc? root = some authored) (selected : graph.findProc? root = some q)
    (checked : Composition.Certificate decls graph root hosted) (inputs : Composition.Inputs graph.records q.decl args)
    (funds : Asset.capacity.frame args ≤ m.held) (providers : Accounted graph oracle)
    (run : Provider.Execution cert.meaning policy oracle (Machine.frame authored args) [] m host stop final state) :
    Balance (fun a => a.frame args) m (remaining (.stop stop final)) final ∧
      ∀ ok slots, stop = .returned ok slots → Composition.Outputs graph.records q.decl args ok slots := by
  obtain ⟨actual,exec,same⟩ := (cert.run source selected).mp ⟨stop,run,rfl⟩
  have initial : Reference.Ownership.assets (Machine.frame q args) [] = fun a => a.frame args :=
    funext fun a => a.entry q args
  have preserved := checked.execute selected inputs ⟨_,.root,.entry⟩ (by rw [initial]; exact funds) providers exec
  rw [initial] at preserved
  cases stop <;> cases actual <;> simp only [Link.outcome,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at same
  · obtain ⟨rfl,rfl⟩ := same
    refine ⟨preserved,?_⟩
    intro _ _ e
    cases e
    exact Provider.responds checked selected providers.1 _ _ _ _ _ _ _ inputs exec
  · exact ⟨preserved,by intros; contradiction⟩

end Whole

namespace Frame
open Reference.Interleaving
open Scheduler (Task)

def Described (graph : Checked) (policy : RunPolicy) (proc : CheckedProc)
    (start : Slots) (pc : Nat) (slots : Slots) :=
  ∀ commands ctx (e : Expansion commands ctx graph proc),
    ∃ i events, Order.Reached e.source proc i pc ∧ Order.Actual graph proc policy start pc slots events ∧
      Order.Authored e.source proc.decl policy start i slots events

theorem described (path : Provider.History graph policy supplied proc start pc slots)
    (size : start.size = proc.decl.slots.length) : Described graph policy proc start pc slots := by
  intro _ _ e
  obtain ⟨events,actual⟩ := Order.traced path
  obtain ⟨i,at_,authored⟩ := e.ordered.prefix size actual
  exact ⟨i,events,at_,actual,authored⟩

/-- Each parked continuation came from an ordered prefix. Its in-flight
    arguments now belong to the child frame. -/
def AtCall (graph : Checked) (policy : RunPolicy) (k : Machine.Continuation) :=
  ∃ start before, Described graph policy k.caller.proc start k.caller.pc before ∧
    k.caller.slots = moveArgs before k.args

private theorem saved (path : Provider.SavedPath p policy supplied q initial f start ks)
    (parked : Hosted.Suspended source p ks) : ∀ k ∈ ks, AtCall p policy k := by
  induction path with
  | root => simp
  | @push proc first ks pc s name ts xs ws y n actual parents child stack path site prepared found _ ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp parked
    obtain ⟨_,typed,width,_⟩ := head
    have size : first.size = proc.decl.slots.length := by
      simpa only [moveArgs_size,path.frame_size] using width.trans typed.1
    exact List.forall_mem_cons.mpr ⟨⟨first,s,described path size,rfl⟩,ih tail⟩

def Position (graph : Checked) (policy : RunPolicy) (a : Scheduler.Activation) :=
  (∃ start, Described graph policy a.frame.proc start a.frame.pc a.frame.slots) ∧
    ∀ k ∈ a.stack, AtCall graph policy k

private theorem position (a_ : Hosted.Live source p names policy q args a) : Position p policy a := by
  obtain ⟨start,trail,path⟩ := a_.history
  exact ⟨⟨start,described path (path.frame_size.symm.trans a_.site.typed.1)⟩,saved trail a_.parked⟩

inductive Ordered (p : Checked) (policy : RunPolicy) : CheckedProc → Slots → Task → Prop where
  | active (seen : Position p policy a) : Ordered p policy q args (.active a)
  | joining (seen : Position p policy a)
      (left : Ordered p policy l (gather a.frame.slots gate.left) x)
      (right : Ordered p policy r (gather a.frame.slots gate.right) y) :
      Ordered p policy q args (.joining (suspend a gate) gate cut x y)
  | done (site : q.code[pc]? = some (.ret ok))
      (steps : Described p policy q (entrySlots q args) pc slots)
      (returns : Composition.Outputs p.records q.decl args ok slots) :
      Ordered p policy q args (.returned (.returned ok slots) held banks)

theorem ordered (live : Hosted.Visits source p names policy q args t) : Ordered p policy q args t := by
  induction live with
  | active here => exact .active (position here)
  | done arity ret outputs =>
    obtain ⟨pc,path,site⟩ := ret
    exact .done site (described path (by simp [entrySlots,Proc.slots,arity])) outputs
  | joining here _ _ _ _ _ l r => exact .joining (position here) l r

theorem Ordered.returned (order : Ordered graph policy q args (.returned stop held banks))
    (t : Expansion commands ctx graph q) :
    ∃ ok slots pc i events, stop = .returned ok slots ∧
      Order.Actual graph q policy (entrySlots q args) pc slots events ∧
      Order.Authored t.source q.decl policy (entrySlots q args) i slots events ∧
      t.script.forms[i]? = some (.halt ok) ∧ Composition.Outputs graph.records q.decl args ok slots := by
  cases order with
  | done exit path outputs =>
    obtain ⟨_,_,visit,actual,authored⟩ := path _ _ t
    exact ⟨_,_,_,_,_,rfl,actual,authored,t.ordered.exit visit exit,outputs⟩

end Frame

namespace Whole
open Reference.Interleaving
variable {v : Selection.Validation src linked graph named root}

def Translated (ctx : Selection.Context) (p : Checked) (q source : CheckedProc) (named : Selection.Names) :
    Authored → Prop
  | .framed s => ∃ body : Frame.Translation {s with inst := []} ctx p q, body.proc = source
  | .value s => ∃ body : Values.Translation (s.concrete named) ctx p q, body.checked.proc = source

theorem Certificate.authored (all_ : Certificate catalog v)
    (readFrom : catalog root = .ok (some s)) (entry : graph.findProc? root = some q) :
    ∃ proc, all_.meaning.findProc? root = some proc ∧ Translated v.context graph q proc named s := by
  cases s with
  | framed s =>
    obtain ⟨_,here,body,first⟩ := all_.framed all_.forward.rootMem v.instance_ readFrom
    cases Option.some.inj (here.symm.trans entry)
    exact ⟨_,first,body,rfl⟩
  | value s =>
    obtain ⟨_,here,body,first⟩ := all_.value all_.forward.rootMem v.instance_ readFrom
    cases Option.some.inj (here.symm.trans entry)
    exact ⟨_,first,body,rfl⟩

/-- The suspended caller and every active or retired worker have ordered
    histories under their individual source translations. This is a
    per-activation observation, with no assumed serial order of writes. -/
theorem Certificate.scheduled (all_ : Certificate catalog v)
    {c : Hosted.Certificate input graph root} {w : Scheduler.World}
    (source : catalog root = .ok (some s))
    (inputs : Composition.Inputs graph.records c.proc.decl args)
    (answers : Hosted.Respondent graph c.frame.names driver)
    (accounts : Hosted.Accounted driver graph bank)
    (funds : Asset.capacity.frame args + bank host .capacity ≤ w.memory.held)
    (ran : Hosted.run driver graph cfg policy (Execution.start c.proc args banks)
      (w,host) ticks admit = .ok (task,m,next)) :
    (∃ proc, all_.meaning.findProc? root = some proc ∧ Translated v.context graph c.proc proc named s) ∧
      Frame.Ordered graph policy c.proc args task ∧
      Hosted.Inventory input graph c.proc args task ∧
      Balance (fun a => a.frame args + bank host a) w.memory (Hosted.total bank task next) m.memory ∧
      Ownership.Appends w.memory m.memory ∧
      (Hosted.permissions graph c.frame.names → Hosted.Protected graph.records c.proc args w.memory m.memory) := by
  obtain ⟨frames,trace⟩ := Hosted.prefixes inputs answers ran
  exact ⟨all_.authored source c.resolved,Frame.ordered (frames.visits c.control),frames.inventory,
    Hosted.balanced inputs answers accounts funds ran,trace.receipts,fun permits =>
      Hosted.protectedBytes inputs permits answers ran⟩

/-- The last observation of a faulting root is the typed stack just
    before disposal. There are no active frames after that transition. -/
theorem Certificate.unwinds (all_ : Certificate catalog v)
    {c : Hosted.Unwind input graph root} {w : Scheduler.World}
    (source : catalog root = .ok (some s))
    (inputs : Composition.Inputs graph.records c.proc.decl args)
    (answers : Hosted.Respondent graph c.frame.names driver)
    (accounts : Hosted.Accounted driver graph bank)
    (funds : Asset.capacity.frame args + bank host .capacity ≤ w.memory.held)
    (ran : Hosted.run driver graph cfg policy (Execution.start c.proc args banks)
      (w,host) ticks admit = .ok (task,m,next)) :
    (∃ proc, all_.meaning.findProc? root = some proc ∧ Translated v.context graph c.proc proc named s) ∧
      Balance (fun a => a.frame args + bank host a) w.memory (Hosted.total bank task next) m.memory ∧
      (Hosted.permissions graph c.frame.names → Hosted.Protected graph.records c.proc args w.memory m.memory) ∧
      Ownership.Appends w.memory m.memory ∧
      ((Frame.Ordered graph policy c.proc args task ∧ Hosted.Inventory input graph c.proc args task) ∨
       ∃ a before, Frame.Ordered graph policy c.proc args (.active a) ∧
        Hosted.Inventory input graph c.proc args (.active a) ∧ Hosted.Terminal graph policy a before task m) := by
  refine ⟨all_.authored source c.resolved,c.balanced inputs answers accounts funds ran,
    fun permits => c.protectedBytes inputs permits answers ran,?_⟩
  rcases (c.prefixes inputs answers ran).outcome with ⟨live,path⟩ | ⟨a,before,path,live,stop⟩
  · exact ⟨path.receipts,.inl ⟨Frame.ordered (live.visits c.control),live.inventory⟩⟩
  · refine ⟨?_,.inr ⟨a,before,Frame.ordered (live.visits c.control),live.inventory,stop⟩⟩
    cases stop
    exact path.receipts.trans (Ownership.Appends.dispose ..)

/-- Destination cells can own payloads between worker settlement and
    collection. Include that pending store in the same source account. -/
theorem Certificate.arena (all_ : Certificate catalog v)
    {c : Ownership.Arena.Certificate input graph root} {w : Scheduler.World}
    (source : catalog root = .ok (some s)) (control : Hosted.Control graph c.names)
    (inputs : Composition.Inputs graph.records c.root.decl args)
    (store : Ownership.Arena.Valid graph.records tags w.memory)
    (answers : Hosted.Respondent graph c.names driver) (accounts : Hosted.Accounted driver graph bank)
    (funds : Asset.capacity.frame args + bank host .capacity + Ownership.Arena.pending .capacity w.memory ≤ w.memory.held)
    (authorized : Ownership.Arena.Authorized tags driver graph cfg policy admit
      (Execution.start c.root args banks) (w,host) ticks)
    (ran : Hosted.run driver graph cfg policy (Execution.start c.root args banks)
      (w,host) ticks admit = .ok (task,m,next)) :
    (∃ proc, all_.meaning.findProc? root = some proc ∧ Translated v.context graph c.root proc named s) ∧
      Frame.Ordered graph policy c.root args task ∧ Hosted.Inventory input graph c.root args task ∧
      Ownership.Arena.Valid graph.records tags m.memory ∧
      Ownership.Arena.Balance (fun a => a.frame args + bank host a) w.memory (Hosted.total bank task next) m.memory ∧
      Ownership.Appends w.memory m.memory ∧
      (Hosted.permissions graph c.names → Hosted.Protected graph.records c.root args w.memory m.memory) := by
  obtain ⟨frames,trace,valid,balance⟩ := c.parallel control inputs store answers accounts funds authorized ran
  exact ⟨all_.authored source c.resolved,Frame.ordered (frames.visits control),frames.inventory,
    valid,balance,trace.receipts,fun permits => c.protectedBytes control permits inputs store answers accounts funds authorized ran⟩

end Whole
end Vive.Compiler.Correspondence

