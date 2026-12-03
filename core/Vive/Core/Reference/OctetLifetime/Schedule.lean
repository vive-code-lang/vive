-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Running
import Vive.Core.Reference.Interleaving.UnwindProof

namespace Vive.Core.Reference.OctetLifetime
open Interleaving
open Hosted (SameSlots run)
open FrameOccupancy.Composition (Inputs)
variable {p : Checked} {q : CheckedProc} {args : Slots}

private theorem Running.trace (plan : Covers p) (state : Running p post base t w.memory)
    (tr : Hosted.Trace driver p cfg policy t w s u v next) : Running p post base u v.memory := by
  induction tr with
  | empty => exact state
  | step ev _ ih => exact ih (state.event plan ev)

private theorem Running.afterFault (state : Running p post base (.active a) w.memory)
    (done : Hosted.Terminal p policy a w t v) : Running p post base t v.memory := by
  obtain ⟨_,_,inv⟩ := state
  cases done
  exact ⟨_,.fault,inv.preserve (.ofRegions rfl rfl)⟩

private theorem Running.prefixes {c : Hosted.Unwind src p name}
    (plan : Covers p) (state : Running p post base t w.memory)
    (tr : Hosted.Unwind.Prefix c args driver cfg policy t w s u v next) : Running p post base u v.memory := by
  induction tr with
  | done => exact state
  | fault _ clean => exact state.afterFault clean
  | step _ ev _ ih => exact ih (state.event plan ev)

private theorem Running.initial (shape : Body p q) (size : args.size = q.decl.args.length) (packed : (store m).Packed) :
    Running p (SameSlots q args) (stock m) (Execution.start q args banks) m :=
  .activated (.initial shape size packed)

theorem Covers.ordinary (plan : Covers p) (cert : Hosted.Certificate src p name)
    (typed : Inputs p.records cert.proc.decl args) (packed : (store w.memory).Packed)
    (host : Hosted.Respondent p cert.frame.names driver)
    (ran : run driver p cfg policy (Execution.start cert.proc args banks) (w,s) ticks admit = .ok (t,v,next)) :
    Running p (SameSlots cert.proc args) (stock w.memory) t v.memory :=
  (Running.initial (plan.body cert.resolved) typed.arity packed).trace plan (Hosted.prefixes (c := cert) typed host ran).2

theorem Covers.unwind (plan : Covers p) (cert : Hosted.Unwind src p name)
    (typed : Inputs p.records cert.proc.decl args) (packed : (store w.memory).Packed)
    (host : Hosted.Respondent p cert.frame.names driver)
    (ran : run driver p cfg policy (Execution.start cert.proc args banks) (w,s) ticks admit = .ok (t,v,next)) :
    Running p (SameSlots cert.proc args) (stock w.memory) t v.memory :=
  (Running.initial (plan.body cert.resolved) typed.arity packed).prefixes plan (cert.prefixes typed host ran)

/-- On an ordinary success or refusal, every worker's lease has ended.
    Both the argument descriptors and the initial allocator layout return. -/
theorem Running.restored (initial : (store m).Packed)
    (state : Running p (SameSlots q args) (stock m) (.returned (.returned tag slots) held rows) n) :
    SameSlots q args slots ∧ Restored m n :=
  ⟨state.done.1,state.done.2.finished initial⟩

end Vive.Core.Reference.OctetLifetime
