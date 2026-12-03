-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Faults
import Vive.Protocol.Completion

/-! The transaction request history of both stock and hosted
    Reference execution. Following the grammar from a fresh session
    determines the transaction store at every finite prefix, including
    prefixes blocked on other protocol or provider calls. -/
namespace Vive.Core.Reference.Interleaving.Authority

open Scheduler (Task World)
open Interface.Settlement (Session operations Settles)
open Runtime.Service (Grants)
variable {id : Nat} {p : Checked} {plan : Plan p}

def requests (commands : List Action) : List Request := commands.filterMap Action.request

private theorem follow {mark : Option Action} {s f : Session}
    (step : Interface.Settlement.Cursor.advance (some s) (signal mark) = some f)
    (rest : f.follow (requests xs) = some end_) :
    s.follow (requests (mark.toList ++ xs)) = some end_ := by
  cases mark with
  | none => cases step; exact rest
  | some cmd =>
    cases e : cmd.request <;> simp [signal,e,Interface.Settlement.Cursor.advance] at step
    · subst f; simpa [requests,e] using rest
    · simpa [requests,e,Session.follow,List.foldlM,step] using rest

theorem Ready.follow {w : World} {s : Session}
    (state : Ready plan id w.protocols d q t (some s)) (valid : (model id).world w.protocols)
    (store : w.protocols.2.2 = s.store id) (ran : Path p t w cmds u v) :
    ∃ f, s.follow (requests cmds) = some f ∧ Ready plan id v.protocols d q u (some f) ∧
      v.protocols.2.2 = f.store id := by
  induction ran generalizing s with
  | nil => exact ⟨s,rfl,state,store⟩
  | next turn path ih =>
    obtain ⟨mid,good,act,_⟩ := state.advance valid turn
    obtain ⟨f,step⟩ := Option.isSome_iff_exists.mp act.permits.present
    have synced := act.agree (by simpa [Agrees] using store)
    rw [step] at mid synced
    obtain ⟨last,done_,ready,eq⟩ := ih mid good (synced f rfl)
    exact ⟨last,Authority.follow step done_,ready,eq⟩

/-- The grammar constrains the entire sequence of invocations, including
    attempts that did not arrive at the recipient. -/
theorem request_path (plan : Plan p) {grants : Grants} (member : q ∈ p.procs)
    (entry : q.decl.capabilities.entry.model = grants.entry)
    (path : Path p (boot q args grants mem id).1 (boot q args grants mem id).2 cmds u v) :
    ∃ f, Session.fresh.follow (requests cmds) = some f ∧
      Ready plan id v.protocols grants.territory q u (some f) ∧ v.protocols.2.2 = f.store id := by
  have ready : Ready plan id (boot q args grants mem id).2.protocols grants.territory q
      (boot q args grants mem id).1 (some .fresh) := .initial member grants entry (some .fresh)
  exact ready.follow (Model.Scheduler.validWorld grants id) rfl path

theorem request_stop (plan : Plan p) (aware : FaultAware plan)
    (entry : Compiler.Service.entry p = .ok (q,grants)) (issued : grants.transaction)
    (path : Path p (boot q args grants mem id).1 (boot q args grants mem id).2
      cmds (.returned stop x banks) v) :
    ∃ result, Session.fresh.follow (requests cmds) = some (.settled result) ∧
      v.protocols.2.2 = (Session.settled result).store id := by
  have e := entry_spec entry
  obtain ⟨f,ok,ready,store⟩ := request_path plan e.member e.fresh path
  cases stop with
  | fault message => exact (ready.mandatory aware (.inr issued)).elim
  | returned b slots =>
    have closed := (e.terminal b).2.2.2
    have recorded := ready.returned.records f rfl (by simp [Grants.territory,Runtime.Service.granted,issued])
    have fin : f.ty = .settled := by simpa [closed, Runtime.Service.granted,issued] using recorded.1.symm
    cases f <;> cases fin
    exact ⟨_,ok,store⟩

/-- A retry can occur only after reconciling an earlier unacknowledged
    request. Unrelated instructions and cancellation polls are silent. -/
theorem pending_reconcile (plan : Plan p) {grants : Grants} (member : q ∈ p.procs)
    (entry : q.decl.capabilities.entry.model = grants.entry)
    (path : Path p (boot q args grants mem id).1 (boot q args grants mem id).2 cmds u v)
    (sent : requests cmds = xs ++ .submit delivered ack :: ys) (uncertain : (delivered && ack) = false) :
    operations ys = [] ∨ ∃ rest, operations ys = .reconcile :: rest := by
  obtain ⟨_,ok,_⟩ := request_path plan member entry path
  rw [sent] at ok
  exact Interface.Settlement.after_uncertain ok uncertain

theorem stop_grammar (plan : Plan p) (aware : FaultAware plan)
    (entry : Compiler.Service.entry p = .ok (q,grants)) (issued : grants.transaction)
    (path : Path p (boot q args grants mem id).1 (boot q args grants mem id).2
      cmds (.returned stop x banks) v) :
    ∃ result, Settles (operations (requests cmds)) result ∧
      v.protocols.2.2 = (Session.settled result).store id := by
  obtain ⟨r,done_,eq⟩ := request_stop plan aware entry issued path
  exact ⟨r,Interface.Settlement.settles_iff.mpr done_,eq⟩

theorem lost_ack_stop (plan : Plan p) (aware : FaultAware plan)
    (entry : Compiler.Service.entry p = .ok (q,grants)) (issued : grants.transaction)
    (path : Path p (boot q args grants mem id).1 (boot q args grants mem id).2
      cmds (.returned stop x banks) v) (lost : requests cmds = xs ++ .submit true false :: ys) :
    operations ys = [.reconcile,.finish .applied] ∧ v.protocols.2.2 = ⟨1,[⟨id,.finish⟩]⟩ := by
  obtain ⟨r,done_,eq⟩ := request_stop plan aware entry issued path
  rw [lost] at done_
  obtain ⟨trace,rfl⟩ := Interface.Settlement.after_lost_ack done_
  exact ⟨trace,eq⟩

end Vive.Core.Reference.Interleaving.Authority
