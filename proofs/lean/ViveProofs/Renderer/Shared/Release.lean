-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Shared.Layout

/-! Returning from a physical frame only changes the allocation
    limit. Reading the surviving cells gives exactly the isolated
    model's restoration, for either status. -/
namespace ViveProofs.Renderer.Shared
open Vive.C.Scalar Vive.C.Scalar.Shared
variable {parent : Frame} {site : Invocation} {addr : Address} {n i k : Nat} {before after_ : Store}

def Protects (frame : Frame) (s t : Store) := ∀ k, Outside frame k → t k = s k

/-- Objects in earlier allocations are preserved outside the
    addresses visible to the current activation. -/
def Retains (limit : Nat) (active : Frame) (s t : Store) := ∀ k, k < limit → Outside active k → t k = s k

theorem Retains.update (prev : Retains lim f s t) (ok : Protects f t u) : Retains lim f s u :=
  fun i bound off => (ok i off).trans (prev i bound off)

theorem writes_through (ptr : borrowed site addr i = some k) :
    parent.view (put before ((parent.nest site addr n).slot i) cell) k = some cell := by
  simp [Frame.view,borrowed_slot ptr,put]

theorem expires (local_ : borrowed site addr i = none) :
    parent.release after_ ((parent.nest site addr n).slot i) = none := by
  rw [fresh_slot local_,Frame.release,if_neg (by omega)]

theorem restored (ok : Valid parent before) (refs : Loan parent site addr)
    (kept : Retains parent.limit (parent.nest site addr n) before after_) :
    parent.view (parent.release after_) =
      site.restore addr (parent.view before) ((parent.nest site addr n).view after_) := by
  funext i
  unfold Invocation.restore
  cases ref : site.referent addr i with
  | none =>
    change parent.release after_ (parent.slot i) = before (parent.slot i)
    by_cases pos : parent.slot i < parent.limit
    · exact (if_pos pos).trans (kept _ pos (refs.unlent pos ref))
    · simp [Frame.release,pos,ok.bounded _ (Nat.le_of_not_gt pos)]
  | some j =>
    have arg := (referent_iff refs.separate).mp ref
    simp [Frame.view,Frame.release,refs.live arg,borrowed_slot arg]

theorem released (ok : Valid parent before) (kept : Retains parent.limit (parent.nest site addr n) before after_) :
    Valid parent (parent.release after_) ∧ Protects parent before (parent.release after_) := by
  refine ⟨⟨ok.distinct,fun _ h => if_neg (Nat.not_lt.mpr h)⟩,?_⟩
  intro i off
  by_cases pos : i < parent.limit
  · exact (if_pos pos).trans (kept _ pos (outside_child pos (fun _ j _ => off j)))
  · simp [Frame.release,pos,ok.bounded i (Nat.le_of_not_gt pos)]

end ViveProofs.Renderer.Shared
