-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Resources.Receipts
import ViveProofs.ABI.Resources.Plan
import Vive.Core.Native.Resources.Source
import ViveProofs.ABI.Mapped.Owners.Accounting
import ViveProofs.ABI.Mapped.Owners.Runtime.Acquire

/-! The linked runtime releases exactly the ordered owners selected
by the parsed program. Its event stream retains each actual free
argument, including null for a successfully issued empty owner. -/
namespace ViveProofs.ABI.Resources

open Vive.C.Resources
open Vive.Core.Reference (Value)

open Vive.C.Mapped.Owners (Buffer Ledger Helpers free)
open Vive.C.Mapped.Owners.Runtime (Checked)
open ViveProofs.ABI.Mapped.Owners (Paired)

def applied (book : Ledger) (xs : Trace) : Ledger :=
  {book with
    released := book.released ++ (inventory xs).owners.toArray
    held := book.held - (inventory xs).capacity
    events := book.events ++ (xs.map (fun b => Vive.C.Mapped.Owners.Event.free b.pointer)).toArray}

private theorem empty (before : Ledger) : applied before [] = before := by simp [applied,inventory]

private theorem through (b : Buffer) (l : Ledger) (xs : Trace) : applied (free l b) xs = applied l (b :: xs) := by
  cases b with
  | mk id data =>
    cases id <;>
      simp [applied,inventory,free,Array.append_assoc,Nat.sub_sub]

theorem replay (xs : Trace) (l : Ledger) : Trace.replay .specified l xs = some (applied l xs) := by
  induction xs generalizing l with
  | nil => rw [empty]; rfl
  | cons b xs ih =>
    rw [←through]
    change Trace.replay .specified (free l b) xs = _
    exact ih _

theorem behavior (rep : Represents t x v) (l : Ledger) :
    t.plan.execute .specified x l = some (x.cleared,applied l x.trace) := by
  have ran := rep.performs
  unfold Performs at ran
  simp [Plan.execute,ran,replay]

theorem paired (rep : Represents t x v) (prior : Paired l m) :
    Paired (applied l x.trace) (Vive.Core.Reference.release v m) := by
  rw [rep.releases m]
  obtain ⟨attempts,issued,released,held⟩ := prior
  constructor <;> simp [applied,Vive.Core.Reference.Destruction.Inventory.apply,attempts,issued,released,held]

theorem linked (rt : Checked observe text) (spec : Vive.Core.Native.Resources.Checked registry records ty alias name)
    (rep : Represents spec.shape x v) (prior : Paired l m) :
    (registry.plan alias name).bind (fun p => p.execute rt.library.link x l) =
        some (x.cleared,applied l x.trace) ∧
      Paired (applied l x.trace) (Vive.Core.Reference.release v m) := by
  rw [spec.destructor,Mapped.Owners.Header.linked rt]
  exact ⟨behavior rep l,paired rep prior⟩

end ViveProofs.ABI.Resources
