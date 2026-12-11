-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Fault.Tree
import Vive.Core.Reference.Interleaving.Execute
import Vive.Core.Reference.Scheduler

/-!
VC-018. A terminal scheduler fault has a witness at an earlier visit.
The witness retains the prefix, selected path, worker, program counter
and exact fault message, even when a parent propagates a child's fault.
-/
namespace ViveProofs.Scheduling.Fault
open Vive.Core Reference Interleaving
open Scheduler (Task World)
open Vive.Compiler.Correspondence.Scheduling (Runner trace trace_result stock driven stock_result driven_result)

abbrev Run (σ : Type) := Task → σ → List Nat → Result (Task × σ)

def Occurred (p : Checked) (run : Run σ) (memory : σ → Memory)
    (start : Task) (state : σ) (ticks : List Nat) (msg : String) :=
  ∃ pre tick suffix tree s, ticks = pre ++ tick :: suffix ∧ run start state pre = .ok (tree,s) ∧
    Cause p tree tick (memory s) msg

theorem Occurred.worker (h : Occurred p run memory start state ticks msg) :
    ∃ (q : CheckedProc) (pc : Nat), p.findProc? q.decl.name = some q ∧ q.code[pc]? = some .fault ∧
      msg = s!"{(q.decl.body[pc]?.map (·.location)).getD q.decl.location}: fault in procedure '{q.decl.sourceName}'" := by
  obtain ⟨_,_,_,_,_,_,_,_,w,_,_,raised⟩ := h
  exact ⟨w.frame.proc,w.frame.pc,raised.resolved,raised.site,raised.message⟩

private def resultAt (f : Runner σ) : Run σ := fun t s ticks => (trace f id t s ticks).result

private theorem Occurred.cons (h : Occurred p (resultAt f) memory t u rest msg)
    (prior : Scheduler.visit (f tick) tick s start = .ok (t,u)) :
    Occurred p (resultAt f) memory start s (tick::rest) msg := by
  obtain ⟨pre,i,suffix,tree,v,eq,ran,caused⟩ := h
  refine ⟨tick::pre,i,suffix,tree,v,by simp [eq],?_,caused⟩
  simpa only [resultAt,trace_result,prior,bind,Except.bind] using ran

private theorem Located.history {known : String → Prop} (h : Located p known t) (f : Runner σ)
    (valid : ∀ tick, Preserves p memory (f tick))
    (ran : resultAt f t s ticks = .ok (next,out)) :
    Located p (fun msg => known msg ∨ Occurred p (resultAt f) memory t s ticks msg) next := by
  induction ticks generalizing t s known with
  | nil => cases ran; exact h.map (fun _ => Or.inl)
  | cons tick rest ih =>
    rw [resultAt,trace_result] at ran
    obtain ⟨⟨tree,v⟩,step,tail⟩ := Result.bind_ok ran
    have loc : Located p (fun msg => known msg ∨ Cause p t tick (memory s) msg) tree :=
      Located.visit (tick := tick) (state := s) (f := f tick) h (valid tick) step
    have later := ih loc (s := v) tail
    refine later.map ?_
    rintro msg ((before | now) | after)
    · exact .inl before
    · exact .inr ⟨[],tick,rest,t,s,rfl,rfl,now⟩
    · exact .inr (after.cons step)

def begin (root : CheckedProc) (args : Slots) (held : Vive.Standard.Local) (banks : Array Vive.System.Row) : Task :=
  .active {frame := Machine.frame root args,held,banks}

private theorem raised (found : p.findProc? name = some q) (moves : ∀ i, Preserves p memory (f i))
    (ran : resultAt f (begin q args held banks) start ticks = .ok (.returned (.fault msg) h bs,w)) :
    Occurred p (resultAt f) memory (begin q args held banks) start ticks msg := by
  have loc : Located p (fun _ => False) (begin q args held banks) := .active (entry found)
  cases loc.history f moves ran with
  | fault cause => exact cause.resolve_left id

theorem schedule (found : p.findProc? name = some q)
    (ran : Schedule.run p cfg policy (begin q args held banks) start ticks = .ok (.returned (.fault msg) h bs,w)) :
    Occurred p (Schedule.run p cfg policy) World.memory (begin q args held banks) start ticks msg := by
  have eq : resultAt (stock p cfg policy) = Schedule.run p cfg policy := by
    funext _ _ _; exact stock_result
  rw [←eq] at ran ⊢
  exact raised found (fun _ => stock_preserves) ran

theorem hosted {driver : Hosted.Driver σ} (found : p.findProc? name = some q)
    (ran : Hosted.run driver p cfg policy (begin q args held banks) start ticks allow =
      .ok (.returned (.fault msg) h bs,w)) :
    Occurred p (fun t s ticks => Hosted.run driver p cfg policy t s ticks allow)
      (fun s => s.1.memory) (begin q args held banks) start ticks msg := by
  have eq : resultAt (driven driver p cfg policy allow) = (fun t s ts => Hosted.run driver p cfg policy t s ts allow) := by
    funext _ _ _; exact driven_result
  rw [←eq]
  have seen : resultAt (driven driver p cfg policy allow) (begin q args held banks) start ticks =
      .ok (.returned (.fault msg) h bs,w) := by rwa [eq]
  exact raised found (fun _ => driven_preserves) seen

/-- The history of a faulting built-in execution starts at tick zero
    and runs consecutively. Its raising visit precedes the final return. -/
def Origin (p : Checked) (q : CheckedProc) (args : Slots) (grants : Vive.Runtime.Service.Grants)
    (cfg : Vive.Runtime.Service.RunOptions) (policy : RunPolicy) (limit : Nat) (m : Memory) (msg : String) :=
  let (banks,w) := Scheduler.privateBanks {protocols := grants.shared,memory := m}
    (Vive.System.initial args.size).toArray q.decl.locals.length
  ∃ count ≤ limit, Occurred p (Schedule.run p cfg policy) World.memory (begin q args (grants.initial 17) banks)
    w (List.range count) msg

theorem execute (found : p.findProc? name = some q)
    (ran : Scheduler.execute p q args grants cfg policy fuel m = .ok out) (failed : out.stop = .fault msg) :
    Origin p q args grants cfg policy fuel m msg := by
  obtain ⟨count,bound,_,_,history,_⟩ := Schedule.executed_prefix ran
  rw [failed] at history
  exact ⟨count,bound,schedule found history⟩

theorem callable (found : p.findProc? name = some q) (uses : p.procs.any Capabilities.usesSchedule)
    (ran : Scheduler.callable p q args policy fuel m = .ok (.fault msg,v)) :
    Origin p q args (Vive.Runtime.Service.Grants.ofEntry q.decl.capabilities.entry.model) {} policy fuel m msg := by
  simp only [Scheduler.callable,uses,Bool.not_true,Bool.false_eq_true,if_false,pure_bind] at ran
  obtain ⟨_,_,rest⟩ := Result.bind_ok ran
  obtain ⟨out,step,done⟩ := Result.bind_ok rest
  exact execute found step (Prod.mk.inj (Except.ok.inj done)).1

theorem Origin.worker (h : Origin p root args grants cfg policy fuel m msg) :
    ∃ (q : CheckedProc) (pc : Nat), p.findProc? q.decl.name = some q ∧ q.code[pc]? = some .fault ∧
      msg = s!"{(q.decl.body[pc]?.map (·.location)).getD q.decl.location}: fault in procedure '{q.decl.sourceName}'" := by
  obtain ⟨_,_,h⟩ := h
  exact h.worker

end ViveProofs.Scheduling.Fault
