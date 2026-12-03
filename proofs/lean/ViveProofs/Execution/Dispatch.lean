-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport
import Vive.Core.Reference.Interleaving.UnwindProof
import Vive.Core.Reference.Interleaving.Lifetime

/-! Ownership at every successful prefix of the closed reference scheduler.
    The coverage reader selects an ordinary or an unwinding worker certificate.
    Both account for the whole task tree, including suspended call frames. -/
namespace ViveProofs.Execution
open Vive Vive.Core Vive.Core.Reference
open Interleaving
open FrameOccupancy.Composition (Inputs Outputs)
open Ownership (Asset Appends Balance remaining)
open Vive.Compiler.ProofReport (Workers)

private theorem returned
    (live : Hosted.Forest source graph names policy root args task)
    (done : task = .returned (.returned ok slots) grants banks) :
    Outputs graph.records root.decl args ok slots := by
  subst task
  obtain ⟨_, _, eq, exit⟩ := live.returned
  cases eq
  exact exit

private theorem noReplies : Hosted.Respondent graph names Hosted.closed :=
  fun _ _ _ _ _ _ _ _ _ _ h => by cases h

private theorem noTransfers : Hosted.Accounted Hosted.closed graph (fun _ _ => 0) :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ h => by cases h.reply⟩

/-- Any finite, successful schedule preserves the account across all workers
    and extends both release logs. If the root has taken an ordinary exit,
    its actual result frame meets the specification for the exit taken. -/
theorem scheduledPrefix {world : Scheduler.World} (cert : Workers graph name) (resolved : graph.findProc? name = some root)
    (inputs : Inputs graph.records root.decl args) (funds : Asset.capacity.frame args ≤ world.memory.held)
    (ran : Schedule.run graph cfg policy (Interleaving.Execution.start root args banks) world ticks = .ok (task, after)) :
    Balance (fun a => a.frame args) world.memory (Hosted.held task) after.memory ∧
      Appends world.memory after.memory ∧
      (∀ ok slots grants banks, task = .returned (.returned ok slots) grants banks →
        Outputs graph.records root.decl args ok slots) := by
  have run := Hosted.ordinarySchedule (driver := Hosted.closed) (host := ()) ran
  cases cert with
  | ordinary c =>
    cases Option.some.inj (c.resolved.symm.trans resolved)
    obtain ⟨live, trace⟩ := Hosted.prefixes (c := c) inputs noReplies run
    exact ⟨Hosted.balanced (c := c) inputs noReplies noTransfers funds run, trace.receipts,
      fun _ _ _ _ eq => returned live eq⟩
  | unwind c =>
    cases Option.some.inj (c.resolved.symm.trans resolved)
    refine ⟨c.balanced inputs noReplies noTransfers funds run, ?_⟩
    rcases (c.stock inputs ran).outcome with ⟨live, trace⟩ | ⟨_, _, trace, _, terminal⟩
    · exact ⟨trace.receipts, fun _ _ _ _ eq => returned live eq⟩
    · cases terminal
      exact ⟨trace.receipts.trans (.dispose _ _), fun _ _ _ _ eq => by cases eq⟩

/-- The reference runner uses the root's declared grants and records a
    finite schedule. On a fault its surviving asset count is zero. -/
theorem scheduled {m : Memory} (cert : Workers graph name) (resolved : graph.findProc? name = some root)
    (inputs : Inputs graph.records root.decl args) (funds : Asset.capacity.frame args ≤ m.held)
    (ran : Scheduler.execute graph root args (Runtime.Service.Grants.ofEntry root.decl.capabilities.entry.model)
      cfg policy fuel m = .ok out) :
    Balance (fun a => a.frame args) m (remaining (.stop out.stop out.memory)) out.memory ∧
      Appends m out.memory ∧
      (∀ ok slots, out.stop = .returned ok slots → Outputs graph.records root.decl args ok slots) := by
  obtain ⟨ticks, banks, w, run, same⟩ := Schedule.executed ran
  obtain ⟨balance, receipts, endFrame⟩ := scheduledPrefix cert resolved inputs funds run
  rw [same] at balance receipts
  refine ⟨?_, receipts, fun ok slots eq => endFrame ok slots out.held banks (by rw [eq])⟩
  cases h : out.stop <;> rw [h] at balance <;> exact balance

end ViveProofs.Execution
