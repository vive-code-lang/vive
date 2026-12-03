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

abbrev Link (b : Bridge p u) (claims : List Transfers.Formal) := b.wiring.Link (b.kept claims)

theorem route (h : b.Valid claims) (pos : b.call.args[j]? = some i) : Nonempty (Link b claims i j) :=
  Native.FloatingC.Wiring.Layout.route h.connected pos

theorem route_at (h : b.Valid claims) (inside : j < b.callee.worker.params.length) :
    ∃ i, b.call.args[j]? = some i ∧ Nonempty (Link b claims i j) :=
  Native.FloatingC.Wiring.Layout.route_at h.connected inside

theorem Link.referent (path : Link b claims i j) :
    b.call.site.referent b.caller.worker.address i = if path.child.pointer then some j else none :=
  Native.FloatingC.Wiring.Layout.Link.referent path (ids b.caller)

theorem separate (h : b.Valid claims) (apart : i ∉ b.call.args) :
    b.call.site.referent b.caller.worker.address i = none :=
  Native.FloatingC.Wiring.Layout.separate h.connected (ids b.caller) apart

end ViveProofs.Renderer.Floating.Group
