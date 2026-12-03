-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Execution

/-! Provider waits and replies are observed through the production hosted
    scheduler. The provider can change its private state, a call's slots
    and Reference memory. The service retains its protocol authority
    across each such transition. -/
namespace Vive.Core.Reference.Interleaving.Authority

open Scheduler (Activation Task World)
open Standard (Ctx Territory Local)

open Runtime.Service (RunOptions Grants)
variable {id : Nat} {p : Checked} {plan : Plan p}

/-- The protocol-store guarantee requires no assumptions about the
    contents of a provider's ordinary replies. Other properties such as
    slot typing and byte ownership use their own provider contracts. -/
theorem Ready.hosted {driver : Hosted.Driver σ} {w : World × σ}
    (initial : Ready plan id w.1.protocols d q t) (valid : (model id).world w.1.protocols)
    (ran : Hosted.run driver p cfg policy t w ticks admit = .ok (task,v)) :
    Ready plan id v.1.protocols d q task ∧
      Trace id w.1.protocols (hostedActions driver p cfg policy admit t w ticks) v.1.protocols := by
  obtain ⟨ready,trace,_⟩ := initial.path valid (Path.hosted ran)
  exact ⟨ready,trace⟩

theorem after_hosted (plan : Plan p) (member : q ∈ p.procs) {grants : Grants}
    (entry : q.decl.capabilities.entry.model = grants.entry) (memory : Memory) (args : Slots) (id : Nat) :
    let (t,w) := boot q args grants memory id
    Hosted.run driver p cfg policy t (w,host) ticks admit = .ok (task,v) →
      Ready plan id v.1.protocols grants.territory q task ∧
        Trace id grants.shared (hostedActions driver p cfg policy admit t (w,host) ticks) v.1.protocols := by
  intro ran
  obtain ⟨initial,valid⟩ := start plan q member grants entry args memory id
  exact initial.hosted valid ran

end Vive.Core.Reference.Interleaving.Authority
