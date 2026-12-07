-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Wiring.Passing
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

theorem wiringKinds (b : Bridge p u) : Wiring.Kinds b.wiring := fun _ _ _ into decl => declared into decl

theorem wired (b : Bridge p u) (fetch : b.Source) (before : Here b.caller b.pc s store) : Wiring.Physical b.wiring s store :=
  ⟨distinct b.caller, before.inside, before.callSpace fetch⟩

theorem incoming (fetch : b.Source) (path : Link b claims i j) (pos : b.call.args[j]? = some i)
    (args : Flow.Arguments b.callee.view (arguments b s)) (before : Here b.caller b.pc s store) :
    copied b store j = store (b.caller.worker.address path.parent.place) :=
  Wiring.incoming path pos (wiringKinds b) args (wired b fetch before)

theorem passed (fetch : b.Source) (valid : b.Valid claims) (args : Flow.Arguments b.callee.view (arguments b s))
    (before : Here b.caller b.pc s store) :
    b.call.site.enter b.callee.worker.params (b.callee.worker.storage []) b.caller.worker.address store =
      some (entered b store) := by
  have ar := valid.2.2.2.1.trans valid.2.2.1
  have ready := Wiring.available (Wiring.transferred valid.connected (wiringKinds b) args (wired b fetch before))
  unfold Vive.C.Floating.WorkerCall.enter Invocation.enter
  rw [if_pos ⟨valid.2.1,ar,ready⟩]
  rfl

theorem entering (fetch : b.Source) (valid : b.Valid claims) (args : Flow.Arguments b.callee.view (arguments b s))
    (before : Here b.caller b.pc s store) :
    Here b.callee 0 (initialSlots b s) (entered b store) := by
  have start := Flow.enter args
  refine ⟨start.listed, start.physical, .start ?_, start.narrow⟩
  intro j v var
  obtain ⟨phys,same,prefix_⟩ := Flow.position (ids b.callee) var
  by_cases input : j < b.callee.worker.params.length
  · obtain ⟨i,pos,⟨path⟩⟩ := route_at valid input
    have param := FloatingC.Flow.parameter b.callee.view.body.shape.1 path.into
    cases Option.some.inj (var.symm.trans param)
    rw [same input, entered, if_pos input, incoming fetch path pos args before, initialSlots, arguments,
      entered_slot pos (before.inside path.from_), ← path.valid.1]
    exact Wiring.ordinary path (wiringKinds b) (wired b fetch before)
  · have local_ : ¬b.callee.worker.address v.place < b.callee.worker.params.length := fun lt => input (prefix_ lt ▸ lt)
    have beyond : ¬b.callee.worker.address v.place < (arguments b s).size := by simpa [arguments, valid.2.2.1] using local_
    have fresh : entered b store (b.callee.worker.address v.place) =
        initial b.callee.worker (arguments b s) (b.callee.worker.address v.place) := by
      simp [entered, initial, Vive.C.Scalar.Worker.storage, local_, Array.getElem?_eq_none (Nat.le_of_not_gt beyond)]
    rw [fresh]
    exact Flow.Space.enter (ids b.callee) b.callee.view.body.shape.1 args _ _ var

end ViveProofs.Renderer.Floating.Group
