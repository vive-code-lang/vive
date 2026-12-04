-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Keyed
import ViveProofs.Libraries.Resident.KeySort.Header

/-! Stable vector sorting by the first field of each row. The public
    helpers expose the natural run direction and the permutation
    plan, including its acquired indices and scratch allocation. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.RowsByKey
open Reference Resident.KeySort
open StructuralKeys (Plan)
variable (rs : List Record) (ty : Ty)
structure Input (k : Plan) where
  cap : Nat
  data : Resident.Storage
  sized : data.size < UInt64.size
  valid : ∀ i, i < data.size → suitable k (Resident.contents data i)
  policy : RunPolicy
  mem : Memory
def Input.rows (r : Input k) : Rows := ⟨k,r.cap,r.data,r.sized,r.valid⟩
def operation (op : Resident.KeySort.Operation) : Keyed.Model Input := fun _ r =>
  let v := r.rows
  match op with
  | .direction => ⟨Direction.args v none,r.mem,r.policy,Direction.result v r.mem⟩
  | .permutation => ⟨Planning.args v none,r.mem,r.policy,Planning.result v r.policy r.mem⟩
  | .sort => ⟨Sorting.args v v.data,r.mem,r.policy,Sorting.result v r.policy r.mem⟩
private theorem runs (op : Resident.KeySort.Operation) (h : op.Impl p q k) (r : Input k) :
    (operation op k r).run p q := by
  cases op with
  | direction =>
    obtain ⟨n,tag,ran,fact⟩ := Direction.worker (v:=r.rows) (pol:=r.policy) (m:=r.mem) h
    exact ⟨n,_,_,_,ran,tag,rfl,rfl,rfl,fact⟩
  | permutation =>
    obtain ⟨n,idx,_,ran,fact⟩ := Planning.worker (v:=r.rows) (pol:=r.policy) (m:=r.mem) h
    exact ⟨n,_,_,_,ran,idx,rfl,rfl,fact⟩
  | sort =>
    obtain ⟨n,_,ys,_,ran,fact⟩ := Sorting.worker (v:=r.rows) (pol:=r.policy) (m:=r.mem) h
    exact ⟨n,_,_,_,ran,ys,rfl,fact⟩
def make (op : Resident.KeySort.Operation) (post output refusal frame : String) :=
  Keyed.make (rs:=rs) (ty:=ty) ("Resident.KeySort."++post) "rows of representable length with a declared key in the first field"
    output refusal frame (operation op) fun p q => do
      let k ← StructuralKeys.infer rs .ordering p.procs.length ty
      let g ← op.read p q k.val
      return Keyed.worker k.property (runs op g)
def direction := make rs ty .direction "Direction.Matches" "classifies a nondecreasing, strictly decreasing or mixed run"
  "total" "preserves all rows and memory"
def plan := make rs ty .permutation "Planning.Answer" "returns a stable index permutation in sorted key order"
  "refuses on denial of either scratch allocation" "retains all rows and models scratch acquisition and release"
def sort := make rs ty .sort "Sorting.Outcome" "stably sorts complete rows by their first field"
  "succeeds iff the input is already ordered or both scratch allocations are available"
  "refusal retains all rows, and the final held capacity is the original one"
def registry : Registry
  | "vector_key_run_direction",[k,_] => some (direction rs k)
  | "vector_key_permutation",[k,_] => some (plan rs k)
  | "vector_stable_sort_by_key",[k,_] => some (sort rs k)
  | _,_ => none
end Catalog.RowsByKey

end ViveProofs.Libraries.Authored
