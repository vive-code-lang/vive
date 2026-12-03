-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Hosted.Enter
import ViveProofs.Renderer.Floating.Group.Retention

/-!
# Resuming the mixed caller after an ambient reply

The result frame has the callee’s declared types and exit modes.
Its size covers all source operands. Every live input stays at the
same position, including arguments passed by value. These properties
justify the ordinary caller restoration and the retained values
required by older suspended invocations.
-/

namespace ViveProofs.Renderer.Floating.Hosted

open Vive.Core Reference Native
open Reference.SlotTransfer
open Native.FloatingC.Hosted (Site resume)
open Native.FloatingC.Group (Member)
open Native.FloatingC.Flow (Request)
open Vive.C.Scalar (Store)
open Group (Here)
open Ambient

variable {p : Checked} {u : Vive.C.TranslationUnit} {f : Member p u} {r : Request} {site : Site f r}
variable {pc : Nat} {s : Slots} {store : Store} {out : Effect}
variable {xs : List UInt64} {m : Memory}

abbrev Given (site : Site f r) (s : Slots) (store : Store) (xs : List UInt64) :=
  Leaves.Ready site.leaf.handler (actuals s r.args) (transferred site store) xs
abbrev Returned (site : Site f r) (m : Memory) (store : Store) (xs : List UInt64) (out : Effect) :=
  Leaves.Reply site.leaf.handler m xs (transferred site store) out

def delivered (site : Site f r) (store : Store) (out : Effect) :=
  r.site.restore f.worker.address store (Leaves.resumed site.leaf.handler (transferred site store) out)

theorem size (valid : site.Valid) (ready : Given site s store xs) (reply : Returned site m store xs out) :
    r.args.length = out.slots.size :=
  valid.1.2.1.trans ((Leaves.count site.leaf).trans
    ((Leaves.length site.leaf).trans (Leaves.returned_size ready reply).symm))

theorem by_value (valid : site.Valid) (ready : Given site s store xs) (reply : Returned site m store xs out) :
    Wiring.Preserved site.wiring s out.slots := by
  intro j param seen mode
  obtain ⟨_,_,⟨path⟩⟩ := Native.FloatingC.Wiring.Layout.route_at valid.1 (List.getElem?_eq_some_iff.mp seen).1
  cases Option.some.inj (path.into.symm.trans seen)
  exact Leaves.preserved site.leaf path.decl (path.valid.2.2.1 mode).1 ready reply

theorem leave (valid : site.Valid) (fetch : f.request pc = some r) (here : Here f pc s store)
    (ready : Given site s store xs) (reply : Returned site m store xs out) :
    Here f (resume r out.ok) (restored s r.args out.slots) (delivered site store out) := by
  have re := enter valid fetch here
  have cells := Leaves.carries ready re.aligned reply
  have result : Wiring.Cells site.wiring.params out.slots (Leaves.resumed site.leaf.handler (transferred site store) out) :=
    fun _ _ pos => Leaves.aligned_params site.leaf cells pos
  have restored := Wiring.restore valid.1 (physical site here) result (Nat.le_of_eq (size valid ready reply))
    (by_value valid ready reply)
  exact ⟨(valid.label out.ok).2, Group.resumed_at site.leaf.selected fetch here (by simp [valid.2.1])
    (Leaves.typed site.leaf ready reply), Group.objects restored.cells restored.size⟩

theorem retain (valid : site.Valid) (fetch : f.request pc = some r) (ready : Given site s store xs)
    (reply : Returned site m store xs out) (kept : Group.Kept retention f old s) :
    Group.Kept retention f old (restored s r.args out.slots) := by
  intro i claim
  have role := (Native.FloatingC.Flow.request_spec fetch).1
  have h : (restored s r.args out.slots)[i]? = s[i]? := by
    apply Transfers.caller SlotTransfer.prepare
    intro _
    refine ⟨by simpa using Nat.le_of_eq (size valid ready reply),?_⟩
    intro j pair whole
    have called := retention.called claim f.view.selected role pair whole
    have prior := (retention.accepted called site.leaf.selected).1 (by simp [site.leaf.declared])
    obtain ⟨_,active⟩ := Bool.and_eq_true_iff.mp prior
    cases pos : site.leaf.proc.decl.args[j]? <;> simp [pos] at active
    rw [CallInventory.value_eq_join,Leaves.preserved site.leaf pos active.1.1 ready reply,← CallInventory.value_eq_join]
  exact h.trans (kept _ claim)

end ViveProofs.Renderer.Floating.Hosted
