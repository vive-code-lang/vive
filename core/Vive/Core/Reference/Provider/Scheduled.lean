-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Operations
import Vive.Core.ValueInputs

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

def clearing (d : Proc) (entry : Slot × Nat) : Option Nat :=
  if !ValueInputs.retained d entry.2 && (entry.1.ty == .word || entry.1.ty == .owner) then some entry.2 else none

def cleanup (d : Proc) := d.slots.zipIdx.filterMap (clearing d)

/-- The slot effects observed when a scheduler selects a branch or
    advances a protocol. Waiting does not advance the frame history. -/
inductive Observed (d : Proc) : Op → Slots → Bool → Slots → Prop where
  | gate : Observed d .joinStart s true s
  | choice : Observed d .choice s ok s
  | protocol (other : (op matches .recvWord ..) = false) : Observed d (.protocol op) s ok s
  | refused : Observed d (.protocol (.recvWord block i)) s false s
  | received : Observed d (.protocol (.recvWord block i)) s true (s.set! i (some (.word w)))

  | save : Observed d (.bank (.save bank arg)) s true s
  | missing : Observed d (.bank (.restore dst bank)) s false s
  | restored : Observed d (.bank (.restore dst bank)) s true (s.set! dst (some (.word value)))
  | noView : Observed d (.bank (.views i body)) s false s
  | viewed {s : Slots} {i : Nat} {fresh : Array UInt64} (held : s[i]! = some (.owner token old)) (extent : fresh.size = old.size) :
      Observed d (.bank (.views i body)) s true (s.set! i (some (.owner token fresh)))
  | noCopy : Observed d (.bank (.copy dst i src j n)) s false s
  | copied {s : Slots} {dst : Nat} {fresh : Array UInt64} (held : s[dst]! = some (.owner token old)) (extent : fresh.size = old.size) :
      Observed d (.bank (.copy dst i src j n)) s true (s.set! dst (some (.owner token fresh)))
  | cleared : Observed d (.bank .cleanup) s true (moveArgs s (cleanup d))

theorem Observed.size (step : Observed d op s ok t) : t.size = s.size := by
  cases step <;> simp [Array.set!_eq_setIfInBounds,moveArgs_size]

end Vive.Core.Reference.Provider
