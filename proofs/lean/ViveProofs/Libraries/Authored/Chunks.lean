-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Partitions

/-! Bind both constructors and both directions to the captured Core
    module. Each method retains its ordinary selector evidence. The
    traversal theorem uses the initial token returned by the constructor. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace ChunkFamily
open Reference.Library.Collection
open Sequence (view)
variable {lib : Inventory files}

structure Method (lib : Inventory files) (ty : Ty) (name : String) (r : Rule) where
  query : Query lib
  requested : lib.query name [ty]=.ok query
  certificate : Certificate query r
def read (lib : Inventory files) (ty : Ty) (name : String) (r : Rule) : Result (Method lib ty name r) :=
  match h : lib.query name [ty] with
  | .error err => .error err
  | .ok q => (r.certify q).map (Method.mk q h)

def creator (exact_ rev : Bool) := (if rev then "slice_rchunks" else "slice_chunks") ++ if exact_ then "_exact" else ""
def next (exact_ back : Bool) := creator exact_ false ++ if back then "_next_back" else "_next"
abbrev openRule (exact_ rev : Bool) := Catalog.Partitions.chunks rev exact_ false
abbrev stepRule (exact_ back : Bool) := Catalog.Partitions.next back exact_

structure Family (lib : Inventory files) (ty : Ty) (exact_ : Bool) where
  create : (rev : Bool) → Method lib ty (creator exact_ rev) (openRule exact_ rev)
  step : (back : Bool) → Method lib ty (next exact_ back) (stepRule exact_ back)
private def both {I : Bool → Type} (f : (b : Bool) → Result (I b)) : Result ((b : Bool) → I b) := do
  let left ← f false
  let right ← f true
  return fun | false => left | true => right
def certify (lib : Inventory files) (element : Ty) (exact_ : Bool) : Result (Family lib element exact_) := do
  let creates ← both (fun b => read lib element (creator exact_ b) (openRule exact_ b))
  let steps ← both (fun b => read lib element (next exact_ b) (stepRule exact_ b))
  return ⟨creates,steps⟩

def Family.workers (s : Family lib ty e) : Chunks.Workers e where
  graph b := (s.step b).certificate.selected.graph
  proc b := (s.step b).certificate.selected.proc
  checked b := (s.step b).certificate.proof

theorem Family.traversal (s : Family lib ty e) (fit : Laws.bounded view r) (pos : Chunks.positive r)
    (rev : Bool) (calls : List Bool) (enough : (Chunks.initial r view rev e).count ≤ calls.length) :
    let c := (s.create rev).certificate
    let initial := Chunks.initial r view rev e
    (Laws.observed r [store view,bits Rows.width] 1 (some [Chunks.encode initial])).runs
      c.selected.graph c.selected.proc c.proof.cost.fixed ∧
    ∃ out chunks, Chunks.Replay s.workers r.policy r.mem (view.view r) initial calls out chunks ∧ out.count=0 ∧
      ∀ i, Chunks.Geometry.occurrences i chunks=Chunks.Geometry.contains i (Chunks.Geometry.remainingRange initial) := by
  refine ⟨?_,s.workers.fromStart fit pos rev calls enough⟩
  let c := (s.create rev).certificate
  have run : ((Chunks.shared rev e).spec r).runs c.selected.graph c.selected.proc c.proof.cost.fixed := c.proof.executes r
  have nz : index r Rows.width ≠ 0 := Nat.ne_of_gt pos
  simpa only [Chunks.shared_exact fit,Chunks.sharedResult,nz,↓reduceIte] using run
end ChunkFamily

end ViveProofs.Libraries.Authored
