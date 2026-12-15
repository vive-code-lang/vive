-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Scan.Worker
import ViveProofs.Libraries.BTree.Pages.Placed

namespace ViveProofs.Libraries.BTree.Pages.Search

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {v : Arena} {w : Indices} {r : Row} {x : Entry.Needle v}

def current (v : Arena) (w : Indices) (width : w.size < UInt64.size) := {v with nodes:=w,words:=width}

def query (x : Entry.Needle v) (width : w.size < UInt64.size) : Entry.Needle (current v w width) :=
  ⟨⟨x.needle,x.ready,x.rank,x.exact_⟩,x.place,x.cut⟩

theorem place (x : Entry.Needle v) (hit : x.rank=some i) : x.place=i := by
  have tied := (x.exact_ _).mp hit
  simpa [Entry.query,Query.equalLeft] using x.cut.tie tied.1 tied.2

theorem expand (old : Entry.Window x l z) (before : a ≤ l) (after : z ≤ b) : Entry.Window x a b :=
  ⟨Nat.le_trans before old.lower,Nat.le_trans old.upper after,fun i hit => by have := old.mayHit i hit;omega⟩

theorem known (yes : x.rank=some i) (lo : a ≤ i) (hi : i < b) : Entry.Window x a b := by
  have eq := place x yes
  refine ⟨by omega,by omega,fun j hit => ?_⟩
  have same := Option.some.inj (yes.symm.trans hit)
  omega

def args (x : Entry.Needle v) (w : Indices) (a i : Nat) (slot : Option UInt64) :=
  #[ref (.owner w.id_ w.table),ref v.entries,ref x.needle,reg a,reg i,slot.map Value.word]

inductive Choice (x : Entry.Needle v) (lo : Nat) (r : Row) : Nat → Option UInt64 → Prop where
  | child (low : i ≤ r.count) (bounds_ : Entry.Window x (lo+r.start i) (lo+r.stop i)) : Choice x lo r i none
  | found (low : i < r.count) (hit : x.rank=some (lo+r.stop i)) : Choice x lo r i (some (r.key i).toUInt64)

/-- Scan the current page against the original store. Page
    rotations and merges do not change keys or sparse addresses. -/
theorem scan (g : Entry.Scan.Layout p q v.projection) (width : w.size < UInt64.size) (b : Block w a h r)
    (binds : Binds v.toStore lo r.slots) (window : Entry.Window x lo (lo+r.slots.length)) (pos : Nat) :
    ∃ (cost i : Nat) (hit : Option UInt64), Returns p pol cost (Machine.frame q (args x w a pos none)) m
      hit.isSome (args x w a i hit) m ∧ Choice x lo r i hit := by
  let z := current v w width
  let needle := query x width
  let t := node (v:=z) b binds
  have range : Entry.Window needle lo (lo+r.slots.length) := ⟨window.lower,window.upper,window.mayHit⟩
  obtain ⟨cost,i,hit,run_,choice⟩ := Entry.Scan.worker (v:=z) (t:=t) (pol:=pol) (m:=m) g range pos
  refine ⟨cost,i,hit,run_,?_⟩
  cases choice with
  | child low span =>
    obtain ⟨l,r⟩ := bounds (v:=z) b binds low
    unfold Entry.below at span
    rw [l,r] at span
    exact .child low ⟨span.lower,span.upper,span.mayHit⟩
  | found low yes =>
    have eq : z.slot (t.rank i)=r.key i := (binds.key low).symm
    rw [eq]
    exact .found low yes

end ViveProofs.Libraries.BTree.Pages.Search
