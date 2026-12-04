-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Buffers.Reservation
import Vive.Core.Native.ObjectC.Buffers.Opening

namespace Vive.Core.Native.ObjectC.Buffers
open Reference Reference.Library
open C.Resources.Factory (Gate)
variable {p : Checked} {policy : RunPolicy} {q : CheckedProc} {m : Memory} {n : UInt64}

private theorem forward (spec : Forward p next q)
    (res : Returns p policy k (Machine.frame spec.worker.proc (start n)) m ok (fields n ok) after) :
    Returns p policy (k+2) (Machine.frame q (start n)) m ok (fields n ok) after := by
  rw [Machine.frame,entry_vacant_locals spec.body.vacant]
  change Returns p policy (k+2) ⟨q,0,start n⟩ _ _ _ _
  have rest : Returns p policy 1 ⟨q,if ok then 1 else 2,fields n ok⟩ after ok (fields n ok) after := by
    cases ok with
    | true => exact ⟨_,ret (spec.body.site 1),rfl⟩
    | false => exact ⟨_,ret (spec.body.site 2),rfl⟩
  exact spec.worker.call (s := start n) (ready := fields n ok) (fuel := 1) (spec.body.site 0) rfl res (Nat.le_refl 2) rfl rest

private abbrev cells (g : Gate) (r : Nat) (n : UInt64) (ok : Bool) : Slots :=
  fields n ok ++ #[input g r]

private theorem gated (spec : Guarded p next g q)
    (res : Returns p policy k (Machine.frame spec.worker.proc (start n)) m ok (fields n ok) after) :
    Returns p policy (5+(k+2)) (Machine.frame q (start n)) m (g.admits && ok)
      (fields n (g.admits && ok)) (if g.admits then after else m) := by
  rw [Machine.frame,spec.entry]
  let r := spec.region
  have gate_ := opened (p := p) (policy := policy) (m := m) spec.probe.cert.down r
  have rest : Returns p policy (k+2) ⟨q,if g.admits then 1 else 3,cells g r n false⟩ m
      (g.admits && ok) (fields n (g.admits && ok)) (if g.admits then after else m) := by
    cases yes : g.admits with
    | false => exact ⟨_,ret (spec.site 3),rfl⟩
    | true =>
      have finish : Returns p policy 1 ⟨q,if ok then 2 else 3,cells g r n ok⟩ after ok (fields n ok) after := by
        cases ok with
        | true => exact ⟨_,ret (spec.site 2),rfl⟩
        | false => exact ⟨_,ret (spec.site 3),rfl⟩
      exact spec.worker.call (s := cells g r n false) (ready := cells g r n ok) (fuel := 1) (spec.site 1) rfl res (Nat.le_refl 2) rfl finish
  exact spec.probe.call (s := cells g r n false) (ready := cells g r n false) (fuel := k+2) (spec.site 0) rfl gate_ (Nat.le_refl 1) rfl rest

def fuel : Script → Nat
  | .capacity _ => 4
  | .pass none body => fuel body + 2
  | .pass (some _) body => 5+(fuel body+2)

def succeeds (s : Script) (policy : RunPolicy) (m : Memory) (n : UInt64) := s.active && allowed policy m n
def remaining (s : Script) (m : Memory) (n : UInt64) := if s.active then finalMemory m n.toNat else m

/-- Complete execution through each call and return of the original
    selection. Rejected views bypass the reservation and keep the old
    ledger. Every reached reservation has its credits restored. -/
theorem returned (spec : Spec p reg code q) (policy : RunPolicy) (m : Memory) (n : UInt64) :
    Returns p policy (fuel code) (Machine.frame q (start n)) m (succeeds code policy m n)
      (fields n (succeeds code policy m n)) (remaining code m n) := by
  induction code generalizing q with
  | capacity f => exact reserved spec.body n
  | pass gate_ child ih =>
    cases gate_ with
    | none => exact forward spec (ih spec.worker.cert)
    | some g =>
      have run_ := gated spec (ih spec.worker.cert)
      cases ok : g.admits <;> simpa [succeeds,remaining,fuel,C.Resources.Factory.Program.active,ok] using run_

end Vive.Core.Native.ObjectC.Buffers
