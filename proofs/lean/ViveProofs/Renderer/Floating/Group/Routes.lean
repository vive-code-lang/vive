-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Group.Budget
import ViveProofs.Renderer.Floating.Flow.Worker
import Vive.Core.Reference.SlotTransfer

/-!
# Physical parameter routes of a mixed call

The source slot, emitted object, formal declaration and argument
expression coincide at every routed position. A reference writes
back at exactly that source index. A by-value formal is supplied
live and covered by the transitive retention proof. Unpassed
objects lie outside the returning pointer arguments.
-/

namespace ViveProofs.Renderer.Floating.Group

open Vive.Core Reference Native
open Vive.C.Scalar (Variable Store CType)
open Native.FloatingC.Group (Member Bridge)
open Native.FloatingC.Workers (storage)

variable {p : Checked} {u : Vive.C.TranslationUnit} {f : Member p u} {b : Bridge p u}
variable {claims : List Transfers.Formal} {pc i j : Nat} {s : Slots} {store : Store}

abbrev Here (f : Member p u) := Flow.Here f.view
abbrev Frame (f : Member p u) := Flow.frameAt f.view

theorem ids (f : Member p u) : Indexed f.worker := indexed f.view.definition

theorem count (f : Member p u) : f.worker.params.length = f.proc.decl.args.length := by
  have h := congrArg List.length f.view.body.signature.1
  simpa using h.symm

theorem variable_at (h : f.worker.params[j]? = some v) : f.worker.vars[j]? = some v := by
  rw [Vive.C.Scalar.Worker.vars, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

theorem declared (h : f.worker.params[j]? = some v) (slot : f.proc.decl.args[j]? = some a) :
    storage a.ty = some v.ty := by
  have eq := congrArg (fun ts : List (Option CType) => ts[j]?) f.view.body.signature.1
  simpa [List.getElem?_map, h, slot] using eq

theorem bound (here : Here f pc s store) : s.size = f.worker.vars.length :=
  (Flow.width here.physical).trans (Flow.size f.view.body.signature).symm

structure Link (b : Bridge p u) (claims : List Transfers.Formal) (i j : Nat) where
  parent : Variable
  child : Variable
  slot : Slot
  from_ : b.caller.worker.vars[i]? = some parent
  into : b.callee.worker.params[j]? = some child
  decl : b.callee.proc.decl.args[j]? = some slot
  valid : b.Binding claims j parent child slot

theorem route (h : b.Valid claims) (pos : b.call.args[j]? = some i) : Nonempty (Link b claims i j) := by
  have k := h.2.2.2.2.1 (i,j) (List.mem_zipIdx_iff_getElem?.mpr pos)
  unfold Bridge.Route at k
  split at k
  · exact ⟨⟨_, _, _, by assumption, by assumption, by assumption, k⟩⟩
  · contradiction

theorem route_at (h : b.Valid claims) (inside : j < b.callee.worker.params.length) :
    ∃ i, b.call.args[j]? = some i ∧ Nonempty (Link b claims i j) := by
  have pos := getElem?_pos b.call.args j (h.2.2.1.symm ▸ inside)
  exact ⟨_, pos, route h pos⟩

theorem Link.referent (path : Link b claims i j) :
    b.call.site.referent b.caller.worker.address i = if path.child.pointer then some j else none := by
  simpa only [ids b.caller _ _ path.from_] using path.valid.2.2.2

theorem separate (h : b.Valid claims) (apart : i ∉ b.call.args) :
    b.call.site.referent b.caller.worker.address i = none := by
  cases hit : b.call.site.referent b.caller.worker.address i with
  | none => rfl
  | some j =>
    obtain ⟨within, pred, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hit
    have v := getElem?_pos b.call.site.args j within
    rw [h.2.2.2.1, h.2.2.1] at within
    obtain ⟨k, pos, ⟨path⟩⟩ := route_at h within
    have arg := Option.some.inj (v.symm.trans path.valid.2.1)
    simp only [arg, ids b.caller _ _ path.from_, Bool.and_eq_true, beq_iff_eq] at pred
    exact (apart (pred.2 ▸ List.mem_of_getElem? pos)).elim

end ViveProofs.Renderer.Floating.Group
