-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Header

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Op

def args (j : Op) (x : Query v) (out : Option Value) :=
  let root := if j.isSet then v.set else v.object
  let flags := if j.hasFlags then some (x.exclusive,x.reverse) else none
  Set.inputs root x.needle flags out

def resident (op : Op) (v : Store) (i : Nat) := match op with
  | .pair | .bound => v.pair i
  | .member | .setBound => v.key i
  | .value | .copy => v.value i

def result (j : Op) (v : Store) (i : Nat) := Get.project (j == .copy) (j.resident v i)

def selects (op : Op) (x : Query v) (i : Nat) :=
  if op.hasFlags then x.Closest i else i < v.n ∧ v.Tied x.needle i

def Result (j : Op) (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Query v) :=
  ∃ (cost : Nat) (rank : Option Nat), (∀ i, rank = some i ↔ j.selects x i) ∧
    Returns p pol cost (Machine.frame q (j.args x none)) m rank.isSome
      (j.args x (rank.map (j.result v.toStore))) m

theorem correct {v : Arena} (j : Op) (g : j.Impl p q v.projection) (valid : Valid v) (x : Query v) :
    j.Result p pol q m x := by
  obtain ⟨u,eq⟩ := Lookup.exists_ v x.needle x.valid
  let exact_ : Lookup v := ⟨x.needle,x.valid,u.rank,eq ▸ u.exact_⟩
  obtain ⟨k,cut⟩ := x.exists_cut
  have near (i) : x.answer k = some i ↔ x.Closest i := cut.closest
  cases j with
  | pair =>
    obtain ⟨cost,run_⟩ := GetPair.worker (m:=m) (pol:=pol) g exact_ valid
    exact ⟨cost,_,exact_.exact_,run_⟩
  | value | copy =>
    obtain ⟨cost,run_⟩ := Get.worker (m:=m) (pol:=pol) g exact_ valid
    exact ⟨cost,_,exact_.exact_,run_⟩
  | member =>
    obtain ⟨cost,run_⟩ := Set.get (m:=m) (pol:=pol) g exact_ valid
    exact ⟨cost,_,exact_.exact_,run_⟩
  | bound =>
    obtain ⟨cost,run_⟩ := Bound.worker (m:=m) (pol:=pol) g cut valid
    exact ⟨cost,_,near,run_⟩
  | setBound =>
    obtain ⟨cost,run_⟩ := Set.bound (m:=m) (pol:=pol) g cut valid
    exact ⟨cost,_,near,run_⟩

end Op

/-- Connect an actual selected worker to the key order granted by its
    concrete map declaration and to a finite strictly ordered store. -/
theorem Header.correct (g : Header rs p q op) (x : Query v) (valid : Valid v) (key : g.schema.projection = v.projection) :
    op.Result p pol q m x :=
  op.correct (key ▸ g.worker) valid x

end ViveProofs.Libraries.BTree
