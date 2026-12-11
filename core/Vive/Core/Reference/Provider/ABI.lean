-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Execution
import Vive.Core.Reference.CallInventory
import Vive.Core.Foreign.Publication

namespace Vive.Core.Reference.Provider

/-- Reconstruct a leaf's logical return frame. The C ABI passes ordinary
    live arguments by value and stages all vacant outputs. Synchronous
    callbacks can update the context before this point. -/
def commit (d : Proc) (inputs staged : Slots) (ok : Bool) : Slots :=
  Array.ofFn fun i : Fin d.args.length =>
    let s := d.args[i]
    if d.liveOnExit ok s then if s.live then inputs[i.val]! else staged[i.val]! else none

variable {d : Proc} {arg : Slot} {i : Nat} {inputs staged : Slots}

theorem commit_at (slot : d.args[i]? = some arg) :
    (commit d inputs staged ok)[i]! =
      if d.liveOnExit ok arg then if arg.live then inputs[i]! else staged[i]! else none := by
  obtain ⟨inRange,rfl⟩ := List.getElem?_eq_some_iff.mp slot
  rw [getElem!_pos _ _ (by simp [commit,inRange])]
  simp [commit]

theorem published (slot : (arg,i) ∈ Foreign.exitWrites d (vacantParams d.args.zipIdx) ok) :
    (commit d inputs staged ok)[i]! = staged[i]! := by
  obtain ⟨decl,vacant,live⟩ := Foreign.mem_exitWrites.mp slot
  simp [commit_at decl,Proc.liveOnExit,live,vacant]

theorem ignored (slot : d.args[i]? = some arg)
    (hidden : (arg,i) ∉ Foreign.exitWrites d (vacantParams d.args.zipIdx) ok) :
    (commit d inputs staged ok)[i]! = (commit d inputs other ok)[i]! := by
  rw [Foreign.mem_exitWrites] at hidden
  cases promised : d.liveOnExit ok arg <;> cases live : arg.live <;>
    simp [commit_at slot,promised,live]
  exact (hidden ⟨slot,live,by simpa [Proc.liveOnExit] using promised⟩).elim

abbrev Payload := Ty → Value → Prop

/-- The host owes a value of the declared type only at positions the
    wrapper actually publishes. Other staged values are arbitrary. -/
def Written (shape : Payload) (d : Proc) (ok : Bool) (staged : Slots) : Prop :=
  ∀ s i, (s,i) ∈ Foreign.exitWrites d (vacantParams d.args.zipIdx) ok →
    ∃ value, staged[i]! = some value ∧ shape s.ty value

theorem Written.output (host : Written shape d ok staged) (slot : d.args[i]? = some arg)
    (vacant : arg.live = false) (promised : d.liveOnExit ok arg = true) :
    ∃ value, (commit d inputs staged ok)[i]! = some value ∧ shape arg.ty value := by
  have written := Foreign.mem_exitWrites.mpr ⟨slot,vacant,by simpa [Proc.liveOnExit] using promised⟩
  rw [published written]
  exact host arg i written

theorem Written.present (host : Written shape d ok staged) (slot : d.args[i]? = some arg)
    (entry : inputs[i]!.isSome = arg.live) :
    (commit d inputs staged ok)[i]!.isSome = d.liveOnExit ok arg := by
  cases promised : d.liveOnExit ok arg
  · simp [commit_at slot,promised]
  cases live : arg.live
  · obtain ⟨v,hit,_⟩ := host.output (inputs := inputs) slot live promised
    rw [hit]; rfl
  · simp [commit_at slot,promised,live,entry]

/-- Conservation by formal position, including complete nested values.
    The boundary transfers precisely the live values removed and staged
    values introduced on this edge. -/
theorem balance (slot : d.args[i]? = some arg) (entry : inputs[i]!.isSome = arg.live) :
    let kept := (commit d inputs staged ok)[i]!
    let taken := if d.liveOnExit ok arg then none else inputs[i]!
    let given := if !arg.live && d.liveOnExit ok arg then staged[i]! else none
    kept.toList ++ taken.toList = inputs[i]!.toList ++ given.toList := by
  dsimp only
  rw [commit_at slot]
  cases was : inputs[i]! <;> cases now : d.liveOnExit ok arg <;> simp_all

/-- Descriptor transport on refusal gives back the original descriptor.
    Success consumes each live buffer and installs each vacant one. -/
theorem buffer (slot : d.args[i]? = some arg) (typed : arg.ty = .buf elem)
    (admitted : Foreign.transfersOnSuccess d arg = true) (entry : inputs[i]!.isSome = arg.live) :
    (commit d inputs staged false)[i]! = inputs[i]! ∧
    (commit d inputs staged true)[i]! = (if arg.live then none else staged[i]!) := by
  obtain ⟨yes,no⟩ := (Foreign.descriptor_exits d arg typed).mp admitted
  rw [commit_at slot,commit_at slot,yes,no,← entry]
  cases inputs[i]! <;> simp

end Vive.Core.Reference.Provider
