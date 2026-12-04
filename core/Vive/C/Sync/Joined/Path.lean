-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Joined.Plan
import Vive.C.Sync.Scheduled.Ledger

/-! Recover the chronological journal of every actual hosted return. The wrapper consumes its creations and clones. On an admitted launch the resulting note sequence interleaves the two actors before the parent samples its counter and performs its four releases. -/
namespace Vive.C.Sync.Joined

open Core.Reference
open Library
open Runtime (Installed Profiles driver)
open Scheduled (Note)
variable {p : Core.Checked} {q : Core.CheckedProc} {lib : Installed text}
variable {s : State} (v : Plan p q) (pr : Profiles p)
def output (n : Option UInt64) : Slots := #[n.map Value.word]

include pr

theorem Plan.path (ran : call (driver lib e) p q inputs s log ok slots) :
    ∃ val, Path v.config v.seed log val ∧ ok = val.isSome ∧ Prefix (output val) slots := by
  obtain ⟨token,tail,rfl,a⟩ := v.create.created pr (begins v.vacant ran) rfl
  cases token with
  | none =>
    obtain ⟨rfl,rfl,vals⟩ := finished v.missing a
    exact ⟨none,.failed,rfl,vals⟩
  | some t =>
    obtain ⟨key,_,rfl,b⟩ := v.counter.created pr a rfl
    cases key with
    | none =>
      obtain ⟨_,rfl,c⟩ := v.undo.sent pr b rfl
      obtain ⟨rfl,rfl,vals⟩ := finished v.fail c
      exact ⟨none,.returned,rfl,vals⟩
    | some k =>
      obtain ⟨_,rfl,c⟩ := v.copy.sent pr b rfl
      obtain ⟨_,rfl,d⟩ := v.clone.sent pr c rfl
      rcases v.launch.join pr d with no|⟨events,_,rfl,actors,yes⟩
      · obtain ⟨rfl,rfl,vals⟩ := v.refused.ran pr no
        exact ⟨some 0,.refused,rfl,vals⟩
      · obtain ⟨result,_,rfl,next_⟩ := v.load.observed pr yes rfl
        obtain ⟨rfl,rfl,vals⟩ := v.finish.ran pr next_
        exact ⟨some result,.launched actors,rfl,vals⟩

theorem Plan.journal (coverage : Scheduled.Pure p) {policy : Core.RunPolicy} {a : Scheduler.Activation} (outer : a.stack = []) (frame : a.frame = Machine.frame q #[none])
    (ran : Interleaving.Hosted.run (driver lib e) p cfg policy (.active a) (w,h) ticks admit =
      .ok (.returned (.returned ok slots) grants banks,k,last)) :
    ∃ xs val, Interleaving.CallTree.Record Scheduled.observe (driver lib e) p cfg policy admit (.active a) w h ticks
        (.returned (.returned ok slots) grants banks) k last xs ∧
      Scheduled.Records text h xs last ∧ last.heap = h.heap ∧ Path v.config v.seed xs val ∧ ok = val.isSome ∧ Prefix (output val) slots := by
  obtain ⟨xs,record,tree,events⟩ := (Interleaving.CallTree.executed outer Scheduled.observe).mp ran
  rw [frame] at tree
  let s := State.mk 0 0 0 policy #[]
  obtain ⟨n,path,shape⟩ := v.path (s := s) pr tree
  obtain ⟨notes,heap⟩ := Scheduled.records coverage events
  exact ⟨xs,n,record,notes,heap,path,shape⟩

end Vive.C.Sync.Joined
