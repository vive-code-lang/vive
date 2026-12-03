-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Group.Cells
import ViveProofs.Renderer.Floating.Group.Physical

/-!
# Entering a private worker from a mixed C activation

A passed pointer aliases an allocated caller object of the declared
carrier. A passed value reads a live initialized argument whose
integer conversion preserves its entire payload. In both cases the
new parameter object holds precisely the bits at the source position.
The remaining objects are fresh automatic storage.
-/

namespace ViveProofs.Renderer.Floating.Group

open Vive.Core Reference Native
open Vive.C.Scalar (Store)
open Native.FloatingC.Group (Bridge)
open Reference.SlotTransfer
open Native.FloatingC.Workers (storage)

variable {p : Checked} {u : Vive.C.TranslationUnit} {b : Bridge p u}
variable {claims : List Transfers.Formal} {pc i j : Nat} {s : Slots} {store : Store}

open Vive.C.Scalar (Invocation Actual)

abbrev copied (b : Bridge p u) (store : Store) :=
  b.call.site.transferred b.callee.worker.params b.caller.worker.address store

def entered (b : Bridge p u) (store : Store) : Store :=
  fun i => if i < b.callee.worker.params.length then copied b store i else b.callee.worker.storage [] i

theorem incoming (path : Link b claims i j) (pos : b.call.args[j]? = some i)
    (args : Flow.Arguments b.callee.view (arguments b s)) (before : Here b.caller b.pc s store) :
    copied b store j = store i := by
  obtain ⟨bits, cell, meaning⟩ := stored before.objects i _ path.from_
  have dest := ids b.caller _ _ path.from_
  have same := path.valid.1
  simp only [copied, Invocation.transferred, path.valid.2.1, path.into, Option.bind_some]
  cases pointer : path.child.pointer
  · obtain ⟨v, found, shape⟩ := args.stored _ _ path.decl (path.valid.2.2.1 pointer).1
    obtain ⟨n, payload⟩ := encodable shape (declared path.into path.decl)
    rw [CallInventory.value_eq_join, arguments, actuals_slot pos (before.inside path.from_)] at found
    obtain ⟨ty,rfl⟩ := meaning v n (Option.join_eq_some.mp found) payload
    have fits := representation_fits payload
    simp [Actual.pass, pointer, dest, cell, guard, ← same, ty, Renderer.convert_id fits]
  · simp [Actual.pass, pointer, dest, cell, same, guard]

theorem passed (valid : b.Valid claims) (args : Flow.Arguments b.callee.view (arguments b s))
    (before : Here b.caller b.pc s store) :
    b.call.site.enter b.callee.worker.params (b.callee.worker.storage []) b.caller.worker.address store =
      some (entered b store) := by
  have ar := valid.2.2.2.1.trans valid.2.2.1
  have ready : ∀ j ∈ List.range b.callee.worker.params.length, (copied b store j).isSome := by
    intro j lt
    obtain ⟨i,pos,⟨path⟩⟩ := route_at valid (List.mem_range.mp lt)
    obtain ⟨_, cell, _⟩ := stored before.objects _ _ path.from_
    rw [incoming path pos args before, cell]
    rfl
  unfold Invocation.enter
  rw [if_pos ⟨valid.2.1,ar,ready⟩]
  rfl

theorem entering (valid : b.Valid claims) (args : Flow.Arguments b.callee.view (arguments b s))
    (before : Here b.caller b.pc s store) :
    Here b.callee 0 (initialSlots b s) (entered b store) := by
  have start := Flow.enter args
  refine ⟨start.listed, start.physical, objects ?_ (bound start)⟩
  intro j v var
  by_cases input : j < b.callee.worker.params.length
  · obtain ⟨i,pos,⟨path⟩⟩ := route_at valid input
    cases Option.some.inj (var.symm.trans (variable_at path.into))
    rw [entered, if_pos input, incoming path pos args before, initialSlots, arguments,
      entered_slot pos (before.inside path.from_), ← path.valid.1]
    exact stored before.objects _ _ path.from_
  · have beyond : ¬j < (arguments b s).size := by simpa [arguments, valid.2.2.1] using input
    have fresh : entered b store j = initial b.callee.worker (arguments b s) j := by
      simp [entered, initial, Vive.C.Scalar.Worker.storage, input, Array.getElem?_eq_none (Nat.le_of_not_gt beyond)]
    rw [fresh]
    exact stored start.objects _ _ var

end ViveProofs.Renderer.Floating.Group
