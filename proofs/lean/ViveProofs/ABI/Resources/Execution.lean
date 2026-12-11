-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ReleaseProof
import ViveProofs.ABI.Resources.Receipts
import ViveProofs.ABI.Resources.Plan
import Vive.Core.Native.Resources.Source
import Vive.C.Resources.Header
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

private theorem through (b : Buffer) (l : Ledger) (xs : Trace) : applied (free l b) xs = applied l (.owner b :: xs) := by
  cases b with
  | mk id data =>
    cases id <;>
      simp [applied,inventory,free,Release.id,Release.capacity,Release.pointer,Array.append_assoc,Nat.sub_sub]

theorem replay (xs : Trace) (l : Ledger) : Trace.replay .specified l xs = some (applied l xs) := by
  induction xs generalizing l with
  | nil => rw [empty]; rfl
  | cons b xs ih =>
    cases b with
    | owner b =>
      rw [←through]
      change Trace.replay .specified (free l b) xs = _
      exact ih _
    | storage a _ =>
      change Trace.replay .specified (freeStorage l a) xs = _
      rw [ih]
      simp [applied,inventory,freeStorage,Release.id,Release.capacity,Release.pointer,Array.append_assoc,Nat.sub_sub]

theorem behavior (rep : Represents t x v) (l : Ledger) :
    t.plan.execute .specified x l = some (x.cleared,applied l x.trace) := by
  have ran := rep.performs
  change t.plan.follow retire absent x = some (x.cleared,x.trace) at ran
  simp [Plan.execute,ran,replay]

theorem paired (rep : RepresentsIn defs depth t x v) (prior : Paired l m) :
    Paired (applied l x.trace) (Vive.Core.Reference.release v m) := by
  rw [rep.releases m]
  obtain ⟨attempts,issued,released,held⟩ := prior
  constructor <;> simp [applied,Vive.Core.Reference.Destruction.Inventory.apply,attempts,issued,released,held]

theorem applied_once (prior : Paired l m) (sep : Vive.Core.Reference.Destruction.Separated m (inventory xs)) :
    (∀ id ∈ (inventory xs).owners, (applied l xs).released.toList.count id = 1) ∧
      (applied l xs).held + (inventory xs).capacity = l.held := by
  obtain ⟨receipts,_,capacity⟩ := sep.returned
  simpa only [applied,Vive.Core.Reference.Destruction.Inventory.apply,prior.held,prior.released] using
    And.intro receipts capacity

theorem linked (rt : Checked observe text) (spec : Vive.Core.Native.Resources.Checked registry records layout ty)
    (rep : Represents spec.shape x v) (prior : Paired l m) :
    (registry.plan (layout.ctype ty) (layout.dropName ty)).bind (fun p => p.execute rt.library.link x l) =
        some (x.cleared,applied l x.trace) ∧
      Paired (applied l x.trace) (Vive.Core.Reference.release v m) := by
  rw [spec.destructor,Mapped.Owners.Header.linked rt]
  exact ⟨behavior rep l,paired rep prior⟩

end ViveProofs.ABI.Resources
