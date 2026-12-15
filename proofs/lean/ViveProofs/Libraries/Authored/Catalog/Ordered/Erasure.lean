-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Model
import ViveProofs.Libraries.BTree.Pop.Header

namespace ViveProofs.Libraries.Authored.Catalog.Ordered.Erasure

open Vive.Core Reference Library BTree
open StructuralKeys (Plan)

structure Input (key : Plan) extends Budget where
  arena : Arena
  order : arena.projection=key
  index_ : Pages.Indexed arena

def model (set last : Bool) : Keyed.Model Input := fun _ x =>
  x.toBudget.spec (Pop.fields set x.arena none) (Pop.post set last x.arena x.mem)

theorem applies (set last : Bool) (g : Pop.Impl p q set last) (x : Input k) :
    (model set last k x).run p q := Pop.pop set last g x.index_

def info (set last : Bool) : Description :=
  ⟨"BTree.Pop.pop","An ordered tree with disjoint aligned pages and a free link for each sparse slot",
   "Transfers the " ++ (if last then "last " else "first ") ++ (if set then "key" else "pair"),
   "An empty tree is returned unchanged",
   "Preserves all other bindings in place, restores a balanced tree, recycles pages and the slot, and preserves memory"⟩

def pop (set last : Bool) (rs : List Record) (key : Ty) :=
  keyed (W:=fun p q _ => Pop.Impl p q set last) rs key (info set last) (model set last)
    (fun p q _ => Pop.read p q set last) (applies set last)

def registry (rs : List Record) : Registry
  | "btree_pop_first",k::_ => some (pop false false rs k)
  | "btree_pop_last",k::_ => some (pop false true rs k)
  | "btree_set_pop_first",k::_ => some (pop true false rs k)
  | "btree_set_pop_last",k::_ => some (pop true true rs k)
  | _,_ => none

end ViveProofs.Libraries.Authored.Catalog.Ordered.Erasure
