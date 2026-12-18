-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Model
import ViveProofs.Libraries.BTree.Relations.Query

namespace ViveProofs.Libraries.Authored.Catalog.Ordered

open Vive.Core Reference Library BTree
open StructuralKeys (Plan)
open IndexedSort (Post)

namespace SetTest

structure Input (key : Plan) extends Budget where
  trees : BTree.Relations.Trees
  keyOrder : trees.a.projection = key

def model (op : Relations.Test) : Keyed.Model Input := fun _ x =>
  x.toBudget.spec (Relations.args x.trees none) fun ok out mem =>
    ∃ ans, ok = ans.isSome ∧ out = Relations.args x.trees ans ∧ op.spec x.trees x.policy x.mem ans mem

theorem applies (op : Relations.Test) (g : op.Impl p q key) (x : Input key) : (model op key x).run p q := by
  have w : op.Impl p q x.trees.a.projection := by rw [x.keyOrder]; exact g
  obtain ⟨n,ans,mem,ran,h⟩ := Relations.Test.correct (m:=x.mem) (pol:=x.policy) x.trees op w
  exact ⟨n,_,_,mem,ran,ans,rfl,rfl,h⟩

def info (op : Relations.Test) : Description :=
  let meaning := match op with
    | .subset => "every left key has an equal right key"
    | .superset => "every right key has an equal left key"
    | .disjoint => "no left key has an equal right key"
  ⟨"BTree.Relations.Test.correct","Two valid degree-five trees with the same structural key order",
    "Returns true iff " ++ meaning,alloc,"Preserves both sets and retires each granted path in reverse acquisition order"⟩

def rule (op : Relations.Test) (rs : List Record) (key : Ty) :=
  keyed rs key (info op) (model op) (fun p q k => op.inspect p q k) (applies op)

def registry (rs : List Record) : Registry := fun name types =>
  match types, Relations.methods.find? (·.name == name) with
  | key::_, some op => some (rule op rs key)
  | _,_ => none

end SetTest

end ViveProofs.Libraries.Authored.Catalog.Ordered
