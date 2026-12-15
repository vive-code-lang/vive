-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Contract
import ViveProofs.Libraries.BTree.Capture

namespace ViveProofs.Libraries.Authored.Catalog.Ordered

open Vive.Core Reference Library BTree
open StructuralKeys (Plan)
open IndexedSort (Post)

structure TreeAt (key : Plan) extends Budget where
  v : Arena
  z : Nat
  tree : Traversal.Shape v z
  order : v.projection = key

theorem TreeAt.valid (x : TreeAt k) : BTree.Valid x.v := by
  rcases x.tree with ⟨a,b,c,_⟩|t
  · exact .inl ⟨a,b,c⟩
  · exact .inr ⟨_,t⟩

def domain := "Valid degree-five tree whose strictly ordered pairs occupy unique sparse slots, with the declared key order"
def keep := "Preserves the complete tree, query and memory"
def absent := "No eligible key, with a vacant output"
def total := "Total for the stated input"
def alloc := "An allocation request is denied"
def once := "Visits each original pair exactly once through exhaustion"

end ViveProofs.Libraries.Authored.Catalog.Ordered
