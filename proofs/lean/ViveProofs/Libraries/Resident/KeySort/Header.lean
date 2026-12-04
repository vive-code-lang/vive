-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Direction.Worker
import ViveProofs.Libraries.Resident.KeySort.Sorting.Worker

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

open FrameOccupancy.Composition

inductive Operation where
  | direction | permutation | sort
  deriving DecidableEq

namespace Operation

def name : Operation → String
  | .direction => "vector_key_run_direction"
  | .permutation => "vector_key_permutation"
  | .sort => "vector_stable_sort_by_key"

def outputs : Operation → List Ty
  | .direction => [.word]
  | .permutation => [.owner]
  | .sort => []

def Impl (p : Checked) (q : CheckedProc) (proj : StructuralKeys.Plan) : Operation → Type
  | .direction => Direction.Layout p q proj
  | .permutation => Planning.Layout p q proj
  | .sort => Sorting.Layout p q proj

def read (p : Checked) (q : CheckedProc) (proj : StructuralKeys.Plan) : (op : Operation) → Option (Impl p q proj op)
  | .direction => Direction.inspect p q proj
  | .permutation => Planning.inspect p q proj
  | .sort => Sorting.inspect p q proj

end Operation

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (op : Operation) where
  elem : Ty
  keyTy : Ty
  payload : Ty
  params : q.decl.args.map (·.ty) = .buf elem :: op.outputs
  pair_ : layout rs elem = .product [keyTy,payload]
  projection : StructuralKeys.Plan
  grant : StructuralKeys.Declared rs .ordering keyTy projection
  worker : op.Impl p q projection

def inspect (rs : List Record) (p : Checked) (q : CheckedProc) (op : Operation) : Option (Header rs p q op) :=
  match h : (q.decl.args.map (·.ty) : List Ty) with
  | .buf t :: out =>
    if eq : out = op.outputs then
      match ht : layout rs t with
      | .product [k,v] => do
        let proj ← StructuralKeys.infer rs .ordering p.procs.length k
        return ⟨t,k,v,h.trans (congrArg (Ty.buf t :: ·) eq),ht,proj.val,proj.property,← Operation.read p q proj.val op⟩
      | _ => none
    else none
  | _ => none

namespace Header

variable [Resources] (h : Header rs p q op)

theorem ready (typed : Shaped rs (layout rs h.elem) v) (sized : h.projection.Sized (key v)) : suitable h.projection v := by
  rw [h.pair_] at typed
  cases typed with
  | @product ts vs size fields =>
    have bound : 0 < vs.length := by rw [← size]; simp
    have hit : vs[0]? = some (Keys.Field (.record vs) 0) := by simp [Keys.Field,bound]
    exact ⟨⟨vs,rfl,hit⟩,h.grant.ready (Shaped.field (.product size fields) rfl hit) sized⟩

def rows (cap : Nat) (xs : Storage) (limit : xs.size < UInt64.size)
    (typed : ∀ i, i < xs.size → Shaped rs (layout rs h.elem) (contents xs i))
    (sizes : ∀ i, i < xs.size → h.projection.Sized (key (contents xs i))) : Rows :=
  ⟨h.projection,cap,xs,limit,fun i bound => h.ready (typed i bound) (sizes i bound)⟩

end Header

end ViveProofs.Libraries.Resident.KeySort
