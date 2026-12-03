-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Phase
import Vive.Compiler.Correspondence.Marked.Replies

/-! A source round can be revisited for as long as a history supplies
replies. This bound concerns the finite prefix being observed. The
callee can stay suspended after its next request. -/

namespace Vive.Compiler.Correspondence.Marked
open Core Reference

/-- A single phase begins at a specified program point. The vacant
slots are proved at entry and on each pass through a loop head. -/
structure PhaseCheck (scope : Scope) (q : CheckedProc) (pc : Nat) (empty : List Nat)
    (turn : Option Header) (plan : Protocol) (limits : Snapshot := {}) : Prop where
  under : ∀ {slots p policy σ} {oracle : Provider.Oracle σ} {m h trace point n k},
    scope.Includes p → slots.size = q.decl.slots.length → EmptyAt slots empty → limits.meet slots →
    Observes p policy oracle q pc slots m h trace point n k →
    Passes turn p policy oracle q ⟨slots,trace⟩ point n k plan trace

theorem PhaseCheck.passes (phase : PhaseCheck scope q pc empty turn plan)
    (admitted : scope.Includes p) (width : slots.size = q.decl.slots.length) (vacant : EmptyAt slots empty)
    (seen : Observes p policy oracle q pc slots m h calls point n k) :
    Passes turn p policy oracle q ⟨slots,calls⟩ point n k plan calls :=
  phase.under admitted width vacant (Snapshot.initial _) seen

theorem PhaseCheck.repeats (phase : PhaseCheck scope q pc [] (some (.recurrent pc cs)) plan cs)
    (admitted : scope.Includes p) (progress : plan.guarded)
    (width : slots.size = q.decl.slots.length) (held : cs.meet slots)
    (seen : Observes p policy oracle q pc slots m h calls point n k) :
    ∃ last tail, Passages plan slots calls last tail ∧ Allows ⟨last,tail⟩ point plan tail := by
  rcases phase.under admitted width (by simp [EmptyAt]) held seen with done | ⟨head,hit,next⟩
  · exact ⟨_,_,.nil,done⟩
  · cases Option.some.inj hit
    obtain ⟨before,tail,values,frame,_,_,split,reach,keep,ready,size,_,later⟩ := next
    have nonempty := reach.nonempty progress
    obtain ⟨last,rest,visits,final⟩ := phase.repeats admitted progress size keep later
    subst calls
    exact ⟨last,rest,.cons reach ready visits,final⟩
termination_by calls.length
decreasing_by
  have pos : 0 < before.length := by cases before <;> simp_all
  simp [split,pos]

end Vive.Compiler.Correspondence.Marked
