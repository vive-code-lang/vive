-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Keyed
import ViveProofs.Libraries.Resident.Stable.Capture
import ViveProofs.Libraries.Resident.Sort.Capture
import ViveProofs.Libraries.Resident.Select.Capture

/-! Order and rank selection on a mutable slice. The logical range
    is relative to its initialized buffer, and comparisons project
    the key declared for the concrete resident type. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.ResidentSort
open Reference Resident
open StructuralKeys (Plan)
variable (rs : List Record) (ty : Ty)
structure Input (k : Plan) where
  data : Resident.Storage
  cap : Nat
  first : UInt64
  count : UInt64
  inside : first.toNat + count.toNat ≤ data.size
  sized : first.toNat + count.toNat ≤ UInt64.size
  valid : ∀ i, i < count.toNat → k.Ready (contents data (i+first.toNat))
  mem : Memory
  policy : RunPolicy
def Input.window (r : Input k) := Natural.window k r.data r.cap r.first r.count r.inside r.sized
private def domain := "in-bounds addressable window with ready keys for the declared ordering"
private def frame := "permutes complete residents within the window, retaining all other elements and the buffer capacity"

def ordered : Keyed.Model Input := fun _ r =>
  let w := r.window
  ⟨w.args r.data,r.mem,r.policy,fun ok out mem =>
    ∃ ys, ok = true ∧ out = w.args ys ∧ mem = r.mem ∧ Unstable.Result w r.data ys 0 w.n true⟩
def unstable := Keyed.make (rs:=rs) (ty:=ty) "Resident.Unstable.Result" domain
  "nondecreasing by declared key" "total" (frame++", preserves memory") ordered fun p q => do
    let g ← Unstable.read rs p q ty
    return Keyed.worker g.declared fun r => by
      obtain ⟨n,ys,run_,h⟩ := g.run (pol:=r.policy) (m:=r.mem) r.cap r.first r.count r.inside r.sized r.valid
      exact ⟨n,_,_,_,run_,ys,rfl,rfl,rfl,h⟩

def orderedStable : Keyed.Model Input := fun _ r =>
  let w := r.window
  ⟨w.args r.data,r.mem,r.policy,fun ok out mem =>
    ∃ ys, ok = true ∧ out = w.args ys ∧ Stable.Sorting.Outcome w r.policy r.mem ys true mem⟩
def stable := Keyed.make (rs:=rs) (ty:=ty) "Resident.Stable.Sorting.Outcome" domain
  "nondecreasing by declared key, retaining the original order of equal keys"
  "total, including fallback after scratch denial" (frame++", models the scratch ledger") orderedStable fun p q => do
    let g ← Stable.read rs p q ty
    return Keyed.worker g.declared fun r => by
      obtain ⟨n,ys,_,run_,h⟩ := g.run (pol:=r.policy) (m:=r.mem) r.cap r.first r.count r.inside r.sized r.valid
      exact ⟨n,_,_,_,run_,ys,rfl,rfl,h⟩

structure Rank (k : Plan) extends Input k where
  position : UInt64
def partition : Keyed.Model Rank := fun _ r =>
  let w := r.toInput.window
  let i := r.position.toNat
  ⟨Select.publicArgs w r.data i,r.mem,r.policy,fun ok out mem => ∃ ys,
    out = Select.publicArgs w ys i ∧ mem = r.mem ∧ (ok = true ↔ i < w.n) ∧ Select.Result w i ok ys⟩
def nth := Keyed.make (rs:=rs) (ty:=ty) "Resident.Select.Result" domain
  "places the selected rank with all preceding keys ≤ it and all following keys ≥ it"
  "out-of-range rank preserves the whole buffer" (frame++", preserves memory") partition fun p q => do
    let g ← Select.read rs p q ty
    return Keyed.worker g.declared fun r => by
      obtain ⟨n,_,ys,run_,h⟩ := g.run (pol:=r.policy) (m:=r.mem) r.cap r.first r.count r.position r.inside r.sized r.valid
      exact ⟨n,_,_,_,run_,ys,rfl,rfl,h⟩
def registry : Registry
  | "slice_sort",[t] => some (stable rs t)
  | "slice_sort_unstable",[t] => some (unstable rs t)
  | "slice_select_nth_unstable",[t] => some (nth rs t)
  | _,_ => none
end Catalog.ResidentSort

end ViveProofs.Libraries.Authored
