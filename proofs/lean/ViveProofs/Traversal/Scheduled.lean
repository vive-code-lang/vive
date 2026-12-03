-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Traversal
import Vive.Core.Reference.Interleaving.UnwindProof
import Vive.Core.Reference.FrameOccupancy.Arena.Visits

/-! # Ranges inside scheduled workers

    Each frame has its own history of range guards, deliveries and
    increments. A suspended caller retains a prefix ending at the
    call, before its arguments move. A pending join retains its
    pre-launch prefix while each child accumulates its own marks. -/
namespace ViveProofs.Traversal.Scheduled

open Vive.Core Reference Vive.Compiler.Correspondence Iteration
open Interleaving
open Scheduler (Task Activation)

private def Located (g : Checked) (q : CheckedProc) := ∃ name, g.findProc? name = some q

def Traced (ctx : Selection.Context) (graph : Checked) (n : Nat) (policy : RunPolicy)
    (start : Slots) (f : Machine.Frame) :=
  ∃ p : Frame.Order.Program, p.graph = graph ∧ p.context = ctx ∧ Frame.Order.Valid p f.proc ∧
    p.script.counts.length = n ∧ ∃ i events,
      Frame.Order.Actual graph f.proc policy start f.pc f.slots events ∧
      Frame.Order.Reached p f.proc i f.pc ∧ Frame.Order.Authored p f.proc.decl policy start i f.slots events ∧
      ∀ loop ∈ p.script.counts, ∃ r marks, resolve p.script loop = .ok r ∧
        Valid r p start.size ∧ Records r p f.proc.decl policy start i f.slots events marks ∧ Enumerates marks

private theorem traces {f : Machine.Frame} (covered : Covered ctx graph f.proc authored n) (sites : 0 < n)
    (size : start.size = f.proc.decl.slots.length)
    (path : Provider.History graph policy supplied f.proc start f.pc f.slots) :
    Traced ctx graph n policy start f := by
  obtain ⟨p,rfl,ctx,agrees,count,all⟩ := covered.schedule sites
  obtain ⟨events,actual⟩ := Frame.Order.traced path
  obtain ⟨i,site,seq⟩ := agrees.prefix size actual
  refine ⟨p,rfl,ctx,agrees,count,i,events,actual,site,seq,?_⟩
  intro loop inside
  obtain ⟨r,resolve_,good⟩ := all loop inside
  rw [←size] at good
  obtain ⟨marks,seen⟩ := (records_iff (r := r)).mpr seq
  obtain ⟨_,order⟩ := good.follows seen
  exact ⟨r,marks,resolve_,good,seen,enumerates order⟩

variable (source : Surface.Selected input src catalog root) (table : SummaryTable source.whole)

/-- Identify the authored definition and its site count in the selected
    range inventory. All declared ranges share one instruction history. -/
def Observed (policy : RunPolicy) (start : Slots) (f : Machine.Frame) :=
  ∃ m ∈ source.whole.members, m.actual = f.proc ∧ ∃ n ∈ table.val,
    Covered source.selection.context source.graph f.proc m.authored n ∧
      (0 < n → Traced source.selection.context source.graph n policy start f)

private theorem observed {f : Machine.Frame} (found : Located source.graph f.proc)
    (size : start.size = f.proc.decl.slots.length)
    (path : Provider.History source.graph policy supplied f.proc start f.pc f.slots) :
    Observed source table policy start f := by
  obtain ⟨_,found⟩ := found
  obtain ⟨m,inside,actual,n,member_,covered⟩ := worker source table found
  exact ⟨m,inside,actual,n,member_,covered,fun sites => traces covered sites size path⟩

def Position (policy : RunPolicy) (a : Activation) :=
  (∃ start, Observed source table policy start a.frame) ∧
    ∀ k ∈ a.stack, ∃ start before, Observed source table policy start {k.caller with slots := before} ∧
      k.caller.slots = moveArgs before k.args

private theorem reaches (found : Located graph q) (calls : Provider.SavedPath graph policy supplied q first proc args ks) :
    Located graph proc := by
  cases calls with
  | root => exact found
  | push _ _ _ _ hit _ => exact ⟨_,Checked.findProc?_eq _ _ ▸ hit⟩

private theorem callers (found : Located source.graph q)
    (calls : Provider.SavedPath source.graph policy supplied q first proc start ks)
    (held : Hosted.Suspended program source.graph ks) :
    ∀ k ∈ ks, ∃ begin_ before, Observed source table policy begin_ {k.caller with slots := before} ∧
      k.caller.slots = moveArgs before k.args := by
  induction calls with
  | root => simp
  | @push proc begin_ ks pc s _ _ _ _ _ _ _ _ _ stack path _ _ _ _ ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp held
    obtain ⟨_,typed,width,_⟩ := head
    have size : begin_.size = proc.decl.slots.length := by
      simpa only [moveArgs_size,path.frame_size] using width.trans typed.1
    have history := observed source table (f := ⟨proc,pc,s⟩) (reaches found stack) size path
    exact List.forall_mem_cons.mpr ⟨⟨begin_,s,history,rfl⟩,ih tail⟩

private theorem live (found : Located source.graph q)
    (active : Hosted.Live program source.graph names policy q args a) : Position source table policy a := by
  obtain ⟨start,stack,path⟩ := active.history
  have seen := observed source table (reaches found stack) (path.frame_size.symm.trans active.site.typed.1) path
  exact ⟨⟨start,seen⟩,callers source table found stack active.parked⟩

inductive Tree (policy : RunPolicy) : CheckedProc → Slots → Task → Prop
  | active (here : Position source table policy a) : Tree policy q args (.active a)
  | done (ret : q.code[pc]? = some (.ret ok)) (seen : Observed source table policy (entrySlots q args) ⟨q,pc,slots⟩) :
      Tree policy q args (.returned (.returned ok slots) held banks)
  | join (here : Position source table policy a) (site : Parallel.site a.frame.proc a.frame.pc = .ok fork)
      (first : Machine.findProc source.graph fork.left.name = .ok l)
      (last : Machine.findProc source.graph fork.right.name = .ok r)
      (left : Tree policy l (Interleaving.gather a.frame.slots fork.left) x)
      (right : Tree policy r (Interleaving.gather a.frame.slots fork.right) y) :
      Tree policy q args (.joining (Interleaving.suspend a fork) fork cut x y)

private theorem tree (seen : Hosted.Visits program source.graph names policy q args task) (found : Located source.graph q) :
    Tree source table policy q args task := by
  induction seen with
  | active here => exact .active (live source table found here)
  | done arity ret _ =>
    obtain ⟨pc,path,site⟩ := ret
    exact .done site (observed source table found (by simp [entrySlots,Proc.slots,arity]) path)
  | joining here site l r _ _ il ir =>
    exact .join (live source table found here) site l r (il ⟨_,Hosted.found l⟩) (ir ⟨_,Hosted.found r⟩)

theorem visits (seen : Hosted.Visits program source.graph names policy q args task)
    (found : source.graph.findProc? name = some q) : Tree source table policy q args task :=
  tree source table seen ⟨name,found⟩

theorem scheduled (scope : Hosted.Certificate program source.graph name)
    (typed : FrameOccupancy.Composition.Inputs source.graph.records scope.proc.decl args)
    (reply : Hosted.Respondent source.graph scope.frame.names driver)
    (ran : Hosted.run driver source.graph cfg policy (Interleaving.Execution.start scope.proc args banks)
      (world,host) ticks admit = .ok (task,v,after)) : Tree source table policy scope.proc args task :=
  visits source table ((Hosted.prefixes (c := scope) typed reply ran).1.visits scope.control) scope.resolved

theorem unwind (scope : Hosted.Unwind program source.graph name)
    (typed : FrameOccupancy.Composition.Inputs source.graph.records scope.proc.decl args)
    (reply : Hosted.Respondent source.graph scope.frame.names driver)
    (ran : Hosted.run driver source.graph cfg policy (Interleaving.Execution.start scope.proc args banks)
      (world,host) ticks admit = .ok (task,v,after)) :
    Tree source table policy scope.proc args task ∨
      ∃ a before, Tree source table policy scope.proc args (.active a) ∧ Hosted.Terminal source.graph policy a before task v := by
  rcases (scope.prefixes typed reply ran).outcome with ⟨states,_⟩ | ⟨a,before,_,states,done_⟩
  · exact .inl (visits source table (states.visits scope.control) scope.resolved)
  · exact .inr ⟨a,before,visits source table (states.visits scope.control) scope.resolved,done_⟩

theorem arena (scope : Ownership.Arena.Certificate program source.graph name) (control : Hosted.Control source.graph scope.names)
    (state : Ownership.Arena.Forest scope policy scope.root args task) : Tree source table policy scope.root args task :=
  visits source table (state.visits control) scope.resolved

variable {source table}

theorem Tree.focus (h : Tree source table policy q args task) (selected : Hosted.focus path task = some a) :
    Position source table policy a := by
  induction h generalizing path with
  | active here =>
    cases path <;> simp [Hosted.focus] at selected
    cases selected; exact here
  | done => cases path <;> simp [Hosted.focus] at selected
  | join _ _ _ _ _ _ l r =>
    cases path with
    | nil => contradiction
    | cons side _ => cases side <;> first | exact l selected | exact r selected

theorem Tree.returned (h : Tree source table policy q args (.returned stop held banks)) :
    ∃ tag slots pc, stop = .returned tag slots ∧ q.code[pc]? = some (.ret tag) ∧
      Observed source table policy (entrySlots q args) ⟨q,pc,slots⟩ := by
  cases h with | done ret seen => exact ⟨_,_,_,rfl,ret,seen⟩

end ViveProofs.Traversal.Scheduled
