-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Group.Enter
import ViveProofs.Renderer.Floating.Group.Retention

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
  rw [bound child, valid.2.2.1, Vive.C.Scalar.Worker.vars, List.length_append]
  omega

theorem restored_objects (valid : b.Valid r.claims) (parent : Here b.caller b.pc s store)
    (child : Here b.callee k out result) (kept : Kept r b.callee (initialSlots b s) out) :
    Objects b.caller.worker b.caller.worker.address (returned b store result) (afterSlots b s out) := by
  have size : (afterSlots b s out).size = b.caller.worker.vars.length := by
    simpa [afterSlots, restored, restoreArgs_size, moveArgs_size] using bound parent
  refine objects ?_ size
  intro i v var
  by_cases passed : i ∈ b.call.args
  · obtain ⟨j,pos,write⟩ := received (out := out) passed (parent.inside var)
    have here := write (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp pos).1 (room valid child))
    obtain ⟨path⟩ := route valid pos
    cases Option.some.inj (var.symm.trans path.from_)
    simp only [afterSlots, here, returned, Invocation.restore, path.referent]
    cases hp : path.child.pointer
    · have holds := kept _ (path.valid.2.2.1 hp).2
      rw [holds, initialSlots, arguments, entered_slot pos (parent.inside path.from_)]
      exact stored parent.objects _ _ path.from_
    · rw [path.valid.1]
      exact stored child.objects _ _ (variable_at path.into)
  · simp only [afterSlots, outside passed, returned, Invocation.restore, separate valid passed]
    exact stored parent.objects _ _ var

theorem leaving (valid : b.Valid r.claims) (fetch : b.Source) (parent : Here b.caller b.pc s store)
    (child : Here b.callee k out result) (kept : Kept r b.callee (initialSlots b s) out)
    (ret : b.callee.proc.code[k]? = some (.ret ok)) :
    Here b.caller (b.resume ok) (afterSlots b s out) (returned b store result) :=
  ⟨(valid.after ok (Member.returns_at child.listed ret)).2, resumed valid fetch parent ret (child.outputs ret),
    restored_objects valid parent child kept⟩

end ViveProofs.Renderer.Floating.Group
