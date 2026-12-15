-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Model
import ViveProofs.Libraries.BTree.Pop.Header
import ViveProofs.Libraries.BTree.Remove.Header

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

structure Query (key : Plan) extends Input key where
  needle : Value
  ready : arena.projection.Ready needle

def erase (op : Remove.Kind) : Keyed.Model Query := fun _ x =>
  x.toBudget.spec (Remove.fields op x.arena x.needle none) (Remove.answer op x.arena x.needle x.mem)

theorem remove (op : Remove.Kind) (g : Remove.Impl p q k op) (x : Query k) : (erase op k x).run p q := by
  have body : Remove.Impl p q x.arena.projection op := by rw [x.order];exact g
  exact Remove.remove op body x.index_ x.ready

def transfer : Remove.Kind → String
  | .pair => "Transfers the resident pair matching the query's declared key"
  | .value => "Transfers the matching value and releases its resident key"
  | .key => "Transfers the matching resident key"

def removal (op : Remove.Kind) (rs : List Record) (key : Ty) :=
  let desc : Description :=
    ⟨"BTree.Remove.remove",(info false false).input ++ " and a ready borrowed query",transfer op,
      "A miss retains every sparse binding and can rebalance the node index",
      "Preserves the query and all surviving slots, restores a balanced tree and accounts for released pages and memory"⟩
  keyed rs key desc (erase op) (fun p q k => Remove.read p q k op) (remove op)

def registry (rs : List Record) : Registry
  | "btree_remove_entry",k::_ => some (removal .pair rs k)
  | "btree_remove",k::_ => some (removal .value rs k)
  | "btree_set_take",k::_ => some (removal .key rs k)
  | "btree_pop_first",k::_ => some (pop false false rs k)
  | "btree_pop_last",k::_ => some (pop false true rs k)
  | "btree_set_pop_first",k::_ => some (pop true false rs k)
  | "btree_set_pop_last",k::_ => some (pop true true rs k)
  | _,_ => none

end ViveProofs.Libraries.Authored.Catalog.Ordered.Erasure
