-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Scheduled.State

/-! A call reads only visible actuals and parks the original pair
of slots. Its returned frame exposes every slot before the caller
receives the results and its grants. -/
namespace Vive.Compiler.Optimization.Scheduled
open Core Reference
open Banks (Context state tick Rows keys)
variable {p q : Checked} {a b : Context} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy}
variable {i pc y n d : Nat} {s t : Slots} {ls rs : Rows} {held : Standard.Local} {w : Scheduler.World}
variable {xs : List Nat} {ok : Bool} {out : Slots} {lo ro : Rows}
open Correspondence.Scheduling (metadata metadata_eq)

theorem Live.resumed (prior : Live p policy a.proc b.proc pc s t ls rs)
    (left : a.proc.code[pc]? = some (.step (.call name ty xs []) y n))
    (right : b.proc.code[pc]? = some (.step (.call name ty xs []) y n))
    (visible : ∀ i ∈ xs, (positions p a.proc b.proc pc).visible i)
    (marks : Covered (positions p a.proc b.proc pc) (positions p a.proc b.proc) y n) (same : keys lo = keys ro) (outputs : Visibility.PrefixEqual xs.length out peer) :
    Live p policy a.proc b.proc (if ok then y else n) (Banks.returned s xs out) (Banks.returned t xs peer)
      (Banks.reassign ls xs lo) (Banks.reassign rs xs ro) :=
  ⟨prior.past.resumed left,prior.here.taken right rfl ok,
    ((prior.agree.move xs).restore visible outputs).widen (marks.taken ok),
    Banks.reassign_size.trans prior.width,Banks.reassign_keys prior.banks same⟩

theorem returning (path : Chain p policy names total a b) (live : Live p policy a.proc b.proc pc s t ls rs)
    (left : a.proc.code[pc]? = some (.ret ok)) (right : b.proc.code[pc]? = some (.ret ok))
    (mask : positions p a.proc b.proc pc = []) : Moves p q names total cfg policy i a b pc s t held ls rs w := by
  have agree := live.agree
  rw [mask] at agree
  cases unmasked agree
  unfold Moves
  cases path with
  | root =>
    simp only [Context.root] at left right
    rw [Banks.ret_tick left,Banks.ret_tick right]
    exact .done live.banks
  | push prev prior l r visible marks _ _ _ =>
    simp only [Context.call] at left right
    rw [Banks.resume_tick left,Banks.resume_tick right]
    cases (Scheduler.rejoin _ _ _).toOption with
    | none => exact .error
    | some _ => exact .next prev (prior.resumed l r visible marks live.banks (fun _ _ => rfl))

theorem calling (path : Chain p policy names total a b) (live : Live p policy a.proc b.proc pc s t ls rs) (links : Linked p q names)
    (left : a.proc.code[pc]? = some (.step (.call name ty xs []) y n)) (right : b.proc.code[pc]? = some (.step (.call name ty xs []) y n))
    (found : (name,xs.length) ∈ names.entries) (visible : ∀ i ∈ xs, (positions p a.proc b.proc pc).visible i)
    (marks : Covered (positions p a.proc b.proc pc) (positions p a.proc b.proc) y n)
    (cut : (metadata a.proc pc).grantCut = (metadata b.proc pc).grantCut)
    (tail : (metadata a.proc pc).tailCall = (metadata b.proc pc).tailCall) :
    Moves p q names total cfg policy i a b pc s t held ls rs w := by
  obtain ⟨worker,len⟩ := links _ found
  have layout := worker.body.layout
  have local_ : worker.after.decl.nativeLeaf = none := layout.2.2.1.symm.trans worker.local_
  have grant : Capabilities.callCut a.proc pc worker.before.decl = Capabilities.callCut b.proc pc worker.after.decl := by
    simp only [Capabilities.callCut,metadata_eq,cut,layout.1.2.2.2.1]
  have extent : (Banks.actuals s xs).size = worker.before.decl.args.length := by simp [Banks.actuals,len]
  have tags := Tags.callFrame path.member extent left worker.source
  unfold Moves
  rw [Banks.call_tick left worker.source worker.local_,Banks.call_tick right worker.target local_]
  simp only [metadata_eq,tail,grant,←args live.agree visible,←Banks.locals layout.1,←Correspondence.Link.entrySlots_eq layout.1]
  cases (Scheduler.partition _ held).toOption with
  | none => exact .error
  | some h =>
    obtain ⟨_,_⟩ := h
    apply Paired.next (path.push live left right visible marks worker.member worker.body len)
    refine ⟨Prior.begin_ extent tags,.entry,rfl,?_,Banks.private_keys (Banks.child_keys live.banks)⟩
    simp [Scheduler.privateBanks,Banks.child_size,Proc.slots,Context.call,len]

end Vive.Compiler.Optimization.Scheduled
