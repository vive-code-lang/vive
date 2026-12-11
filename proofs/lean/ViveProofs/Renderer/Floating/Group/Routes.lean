-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Group.Budget
import ViveProofs.Renderer.Floating.Flow.Execution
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

theorem count (f : Member p u) : f.worker.params.length = f.proc.decl.args.length :=
  (Flow.arity f.view.body.shape.1).symm

theorem declared (h : f.worker.params[j]? = some v) (slot : f.proc.decl.args[j]? = some a) :
    storage a.ty = some v.ty :=
  Flow.param_type f.view.body.shape.1 h slot

theorem distinct (f : Member p u) (i j : Nat) (x y : Variable) (first : f.view.places i = some x)
    (second : f.view.places j = some y) (diff : i ≠ j) :
    f.worker.address x.place ≠ f.worker.address y.place :=
  Flow.separate (q := f.proc) (ids f) i j _ _ (Flow.home first) (Flow.home second) diff

abbrev Link (b : Bridge p u) (claims : List Transfers.Formal) := b.wiring.Link (b.kept claims)

theorem route (h : b.Valid claims) (pos : b.call.args[j]? = some i) : Nonempty (Link b claims i j) :=
  Native.FloatingC.Wiring.Layout.route h.connected pos

theorem route_at (h : b.Valid claims) (inside : j < b.callee.worker.params.length) :
    ∃ i, b.call.args[j]? = some i ∧ Nonempty (Link b claims i j) :=
  Native.FloatingC.Wiring.Layout.route_at h.connected inside

end ViveProofs.Renderer.Floating.Group
