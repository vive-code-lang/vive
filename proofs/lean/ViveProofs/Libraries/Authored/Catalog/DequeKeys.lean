-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeKeys.Binary

namespace ViveProofs.Libraries.Authored.Catalog.DequeSearch
open Vive.Core DequeKeys
variable (rs : List Record) (ty : Ty)

private def input := "A valid circular deque and a query with the declared structural key"
private def frame := "Retains both shared inputs and preserves memory"
def membership : Keyed.Model Query := fun _ r => Keyed.decides r.policy r.mem r.args (Member.found r)
def member := Keyed.make (rs := rs) (ty := ty) "DequeKeys.Member.found" input
  "Returns 1 exactly when the key stream of a logical resident equals the query" "total" frame membership fun p q => do
    let g ← Member.inspect rs p q ty
    return Keyed.worker g.search.witness.declared (Member.run g)

def position (side : Slices.Bounds.Side) : Keyed.Model Query := fun _ r =>
  ⟨r.args none,r.mem,r.policy,fun ok out m =>
    ∃ i, ok = true ∧ out = r.args (IndexedSort.reg i) ∧ m = r.mem ∧ Bounds.Answer r side i⟩
def bound (side : Slices.Bounds.Side) := Keyed.make (rs:=rs) (ty:=ty) "DequeKeys.Bounds.Answer" input
  (match side with
   | .lower => "Logical index in [0, length], separating keys < needle from keys ≥ needle on sorted input"
   | .upper => "Logical index in [0, length], separating keys ≤ needle from keys > needle on sorted input")
  "total" frame (position side) fun p q => do
    let g ← Bounds.named? side rs p q ty
    return Keyed.worker g.worker.witness.declared fun r => by
      obtain ⟨n,i,ran,answer⟩ := Bounds.Named.run side g r
      exact ⟨n,true,_,r.mem,ran,i,rfl,rfl,rfl,answer⟩

def lookup : Keyed.Model Query := fun _ r => ⟨Binary.args r none none,r.mem,r.policy,Binary.post r⟩
def binary := Keyed.make (rs:=rs) (ty:=ty) "DequeKeys.Binary.Answer" input
  "Lower bound and match bit, first equal logical index or insertion index on sorted input" "total" frame lookup fun p q => do
    let g ← Binary.inspect rs p q ty
    return Keyed.worker g.bound.worker.witness.declared (Binary.run g)

def registry : Registry
  | "deque_contains",[ty] => some (member rs ty)
  | "deque_lower_bound",[ty] => some (bound rs ty .lower)
  | "deque_upper_bound",[ty] => some (bound rs ty .upper)
  | "deque_binary_search",[ty] => some (binary rs ty)
  | _,_ => none

end ViveProofs.Libraries.Authored.Catalog.DequeSearch
