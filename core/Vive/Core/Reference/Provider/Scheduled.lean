-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive

namespace Vive.Core.Reference

/-- The scheduler can deny an allocation or a worker launch before
    consulting the value interpreter's own policy. -/
inductive MayDeny : Op → Prop where
  | alloc : MayDeny (.alloc d n)
  | words : MayDeny (.fromWords d xs)
  | reserve : MayDeny (.reserve d n)
  | join : MayDeny .joinStart

end Vive.Core.Reference

namespace Vive.Core.Reference.Provider

/-- The scheduler can deny an allocation before the value machine
    consults its own policy or decline an individual worker launch. -/
def allocation (op : Op) := op matches .alloc .. | .fromWords .. | .reserve ..

def canRefuse (op : Op) := allocation op || (op matches .joinStart)

theorem mayDeny (eligible : canRefuse op) : MayDeny op := by
  cases op <;> first | contradiction | constructor

theorem canRefuse_iff : canRefuse op ↔ MayDeny op :=
  ⟨mayDeny,fun h => by cases h <;> rfl⟩

/-- The slot effects observed when a scheduler selects a branch or
    advances a protocol. Waiting does not advance the frame history. -/
inductive Observed : Op → Slots → Bool → Slots → Prop where
  | gate : Observed .joinStart s true s
  | choice : Observed .choice s ok s
  | protocol (other : (op matches .recvWord ..) = false) : Observed (.protocol op) s ok s
  | refused : Observed (.protocol (.recvWord block i)) s false s
  | received : Observed (.protocol (.recvWord block i)) s true (s.set! i (some (.word w)))

theorem Observed.size (step : Observed op s ok t) : t.size = s.size := by
  cases step <;> simp [Array.set!_eq_setIfInBounds]

end Vive.Core.Reference.Provider
