-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Preservation
import Vive.Core.Reference.OctetLifetime.Machine

namespace Vive.Core.Reference.OctetLifetime
open FrameOccupancy.Composition (Certificate Inputs)
open Interleaving.Hosted (SameSlots)
variable {p : Checked} {q : CheckedProc} {oracle : Provider.Oracle σ} {args slots : Slots}

/-- Only a reply to a typed invocation carries obligations. A callback
    may update its receiver and the bytes behind an input descriptor. -/
abbrev Replies (p : Checked) (oracle : Provider.Oracle σ) :=
  Provider.TypedReplies p oracle Response

theorem Replies.closed : Replies p (@Provider.closed σ) := Provider.TypedReplies.closed

theorem Replies.contract (plan : Covers p) (host : Provider.DirectReplies p oracle) :
    Replies p oracle :=
  host.typed fun found native arity result => Response.ofContract (plan.body found) native arity result

private theorem preserves (plan : Covers p) :
    Provider.Preserves p policy q args Response (After p post base) := by
  intro f ks m path state
  change Session p post base f ks m at state
  exact ⟨state.machine plan,state.response⟩

variable (plan : Covers p) (cert : Certificate src p name hosted) (found : p.findProc? name = some q)
  (typed : Inputs p.records q.decl args) (packed : (store m).Packed)
include plan cert found typed packed

theorem Covers.prefix (host : Replies p oracle)
    (ran : Provider.Prefix p policy oracle q args m before f ks n final) :
    Session p (SameSlots q args) (stock m) f ks n :=
  ((preserves plan).prefix cert found typed host (Session.initial (plan.body found) typed.arity packed) ran).2

theorem Covers.provider (host : Replies p oracle)
    (ran : Provider.Execution p policy oracle (Machine.frame q args) [] m before (.returned ok slots) n final) :
    SameSlots q args slots ∧ Restored m n := by
  obtain ⟨desc,inv⟩ := (preserves plan).finish cert found typed host ⟨_,.root,.entry⟩
    (Session.initial (plan.body found) typed.arity packed) ran
  exact ⟨desc,inv.finished packed⟩

theorem Covers.serial
    (ran : Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (.returned ok slots,n)) :
    SameSlots q args slots ∧ Restored m n :=
  plan.provider cert found typed packed Replies.closed (Provider.Execution.of_exec (host := ()) ran)

end Vive.Core.Reference.OctetLifetime
