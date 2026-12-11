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
variable {ret : Store} {m : Memory}

abbrev Returned (site : Site f r) (s : Slots) (m : Memory) (out : Effect) (ret : Store) :=
  Published site.leaf (gatherArgs s r.args) m out ret

def delivered (_site : Site f r) (store ret : Store) :=
  r.site.restore f.worker.address store ret

theorem size (valid : site.Valid) (reply : Returned site s m out ret) :
    r.args.length = out.slots.size := valid.1.2.1.trans reply.size.symm

theorem by_value (valid : site.Valid) (reply : Returned site s m out ret) :
    Wiring.Supplied site.wiring s out.slots := by
  intro j param seen mode v ready
  obtain ⟨_,_,⟨path⟩⟩ := Native.FloatingC.Wiring.Layout.route_at valid.1 (List.getElem?_eq_some_iff.mp seen).1
  cases Option.some.inj (path.into.symm.trans seen)
  have live := (reply.typed j _ path.decl).1
  rw [CallInventory.value_eq_join,ready] at live
  exact (reply.preserved _ _ path.decl (path.valid.2.2.1 mode).1 live.symm).symm.trans ready

theorem leave (valid : site.Valid) (fetch : f.request pc = some r) (here : Here f pc s store)
    (reply : Returned site s m out ret) :
    Here f (resume r out.ok) (restored s r.args out.slots) (delivered site store ret) := by
  have restored := Wiring.restore_supplied valid.1 (physical site fetch here) reply.carries (Nat.le_of_eq (size valid reply))
    (by_value valid reply)
  exact ⟨(valid.label out.ok).2, Group.resumed_at site.leaf.selected fetch here (by simp [valid.2.1])
    reply.typed, .pure (Flow.ordinary_call (c:=f.view) fetch) restored.cells, Group.returnedBounds fetch here⟩

theorem retain (valid : site.Valid) (fetch : f.request pc = some r) (reply : Returned site s m out ret) (kept : Group.Kept retention f old s) :
    Group.Kept retention f old (restored s r.args out.slots) := by
  intro i claim
  have role := (Native.FloatingC.Flow.request_spec fetch).1
  have h : (restored s r.args out.slots)[i]? = s[i]? := by
    apply Transfers.caller (prepare_empty ..)
    intro _
    refine ⟨by simpa using Nat.le_of_eq (size valid reply),?_⟩
    intro j pair whole
    have called := retention.called claim f.view.selected role pair whole
    have prior := (retention.accepted called site.leaf.selected).1 (by simp [site.leaf.declared])
    obtain ⟨_,active⟩ := Bool.and_eq_true_iff.mp prior
    cases pos : site.leaf.proc.decl.args[j]? <;> simp [pos] at active
    have keep : site.leaf.proc.decl.liveOnExit out.ok _ := match out.ok with
      | true => active.1.2
      | false => active.2
    rw [CallInventory.value_eq_join,reply.preserved _ _ pos active.1.1 keep,← CallInventory.value_eq_join]
  exact h.trans (kept _ claim)

end ViveProofs.Renderer.Floating.Hosted
