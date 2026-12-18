-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Compaction.Emission
import Vive.Core.CursorClose
import Vive.Core.CursorReference
import Vive.Core.CursorVacancy
import Vive.Core.Native.BoundsProof

/-! Opening at zero is valid even for an empty buffer. A front read
takes an unread element, a keep fills a hole, and the short close has
already exhausted its unread suffix. -/
namespace Vive.Compiler.Optimization.Compaction
open Core Core.Reference C.Compaction

private theorem cursor_live (r : readCompact s i = .ok (cap,c)) :
    liveAt s i = .ok (.compact cap c) := by
  obtain ⟨v,read,done⟩ := Result.bind_ok r
  cases v <;> cases done
  exact read

theorem prepared (ran : Native.Lowering.prepare graph entry names observe fresh loans layout inputs opts policy separate imports abi = .ok l)
    (member : w ∈ l.workerFrames) : Optimizer.CursorPlan l.graph w.toProcedure := by
  obtain ⟨pr,optimized,same,_,frames⟩ := Native.Bounds.prepared_workers ran
  rw [same]
  exact Optimizer.run_cursors optimized (frames w member)

variable {q : Request}

theorem Request.elidable (plan : Optimizer.CursorPlan p w)
    (reach : Reachable p policy root args mem w.proc pc s)
    (member : root ∈ p.procs) (arity : args.size = root.decl.args.length)
    (read : q.inputs s = .ok (cap,call)) (skip : q.skips w pc = true) : call.elidable := by
  obtain ⟨kind,i,j⟩ := q
  cases kind <;> try contradiction
  case start arg =>
    cases arg with
    | reg _ => contradiction
    | lit n =>
      change (!(n != 0)) = true at skip
      have zero : n = 0 := by simpa using skip
      subst n
      obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok read
      cases done
      exact Nat.zero_le _
  case next =>
    change w.cursors.admits pc i = true at skip
    have valid : incomingArity p w.proc = true := by
      cases test : incomingArity p w.proc
      · simp [plan.arity test,CursorBounds.Plan.admits] at skip
      · rfl
    obtain ⟨⟨capacity,c⟩,view,end_⟩ := Result.bind_ok read
    cases end_
    obtain ⟨x,t,yes,_⟩ := CursorBounds.Plan.reachable_next (m := mem) (dst := j)
      reach member arity valid skip (cursor_live view)
    simp [LogicalCall.elidable,yes]
  case stop =>
    change (CursorClose.certify w.proc pc i).isSome = true at skip
    let cert := (CursorClose.certify w.proc pc i).get skip
    obtain ⟨start,path⟩ := reach.history
    obtain ⟨capacity,c,live,empty⟩ := cert.exhausted path
    obtain ⟨⟨_,_⟩,view,end_⟩ := Result.bind_ok read
    have seen := cursor_live view
    rw [live] at seen
    cases seen
    cases end_
    exact empty
  case keep =>
    change w.vacancies.admits pc i = true at skip
    rw [plan.vacancies] at skip
    have raw := step (mem := mem) (policy := policy) read
    have yes := CursorVacancy.selected_on_prefix reach skip raw
    obtain ⟨⟨capacity,c⟩,_,tail⟩ := Result.bind_ok read
    obtain ⟨x,_,end_⟩ := Result.bind_ok tail
    cases end_
    change (c.keep x).isSome = true
    cases success : c.keep x
    · simp [Request.reply,LogicalCall.apply,Reply.success,success] at yes
    · rfl

end Vive.Compiler.Optimization.Compaction
