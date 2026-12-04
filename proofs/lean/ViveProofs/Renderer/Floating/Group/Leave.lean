-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Group.Enter
import ViveProofs.Renderer.Floating.Group.Retention
import ViveProofs.Renderer.Floating.Wiring.Restoring

/-!
# Resuming a suspended mixed caller

A matching callee return restores the caller's arguments in order.
For each source slot the final transfer supplies its contents.
C stores the callee object at pointer positions and keeps the old
caller object at by-value positions, whose payload was preserved
through the call. Unpassed objects retain their original contents.
The resumed frame has the typed shape of the reached continuation.
-/

namespace ViveProofs.Renderer.Floating.Group

open Vive.Core Reference Native
open Vive.C.Scalar (Store)
open Native.FloatingC.Group (Member Bridge)
open Reference.SlotTransfer

variable {p : Checked} {u : Vive.C.TranslationUnit} {b : Bridge p u}
variable {claims : List Transfers.Formal} {pc i j : Nat} {s : Slots} {store : Store}

open Vive.C.Scalar (Invocation)
variable {r : Transfers.Retention p seeds} {k : Nat} {result : Store}

abbrev returned (b : Bridge p u) := b.call.site.restore b.caller.worker.address

theorem room (valid : b.Valid claims) (child : Here b.callee k out result) : b.call.args.length ≤ out.size := by
  rw [Flow.width child.physical,valid.2.2.1,count,Proc.slots,List.length_append]
  exact Nat.le_add_right _ _

theorem restored_objects (fetch : b.Source) (valid : b.Valid r.claims) (parent : Here b.caller b.pc s store)
    (child : Here b.callee k out result) (kept : Kept r b.callee (initialSlots b s) out) :
    Flow.Space b.caller.view.places b.caller.worker.address (returned b store result) (afterSlots b s out) := by
  have cells : Wiring.Cells b.callee.worker.params out result := fun _ _ hit =>
    child.parameter hit
  have holds : Wiring.Preserved b.wiring s out := by
    intro j v hit value
    obtain ⟨_,pos,⟨path⟩⟩ := route_at valid (List.getElem?_eq_some_iff.mp hit).1
    cases Option.some.inj (path.into.symm.trans hit)
    have inside : j < (arguments b s).size := by simpa [arguments] using (List.getElem?_eq_some_iff.mp pos).1
    rw [kept _ (path.valid.2.2.1 value).2, initialSlots, entrySlots, Array.getElem?_append_left inside]
  have restored := Wiring.restore valid.connected (wired b fetch parent) cells (room valid child) holds
  exact restored.cells

theorem leaving (valid : b.Valid r.claims) (fetch : b.Source) (parent : Here b.caller b.pc s store)
    (child : Here b.callee k out result) (kept : Kept r b.callee (initialSlots b s) out)
    (ret : b.callee.proc.code[k]? = some (.ret ok)) :
    Here b.caller (b.resume ok) (afterSlots b s out) (returned b store result) :=
  ⟨(valid.after ok (Member.returns_at child.listed ret)).2, resumed valid fetch parent ret (child.outputs ret),
    .pure (Flow.ordinary_call (c:=b.caller.view) fetch) (restored_objects fetch valid parent child kept), returnedBounds fetch parent⟩

end ViveProofs.Renderer.Floating.Group
