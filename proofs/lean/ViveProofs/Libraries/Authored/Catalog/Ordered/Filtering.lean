-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Direction
import ViveProofs.Libraries.BTree.Retain.Step

namespace ViveProofs.Libraries.Authored.Catalog.Ordered

open Vive.Core Reference Library BTree

namespace Filtering

open BTree.Retain
open IndexedSort (ref)

structure Walk (plan : StructuralKeys.Plan) extends TreeAt plan where
  path : Traversal.Tape
  cut : Nat
  ready : Traversal.Current v 0 path cut
  choice : Choice

def Walk.state (x : Walk k) := scan x.v x.choice x.cut

structure Visit (plan : StructuralKeys.Plan) extends TreeAt plan where
  path : Traversal.Tape
  rank : Nat
  live : rank < v.n
  choice : Choice
  space : v.cells.size ≤ v.links.size

def Visit.state (x : Visit k) := scan x.v x.choice x.rank
def Visit.item (x : Visit k) (set : Bool) := box set (x.state.read x.v x.path x.rank)

theorem Visit.hit (x : Visit k) : x.state.holds x.v x.rank :=
  (Prefix.scanned x.v x.choice (Nat.le_of_lt x.live)).holds x.live (Nat.le_refl _)

theorem Visit.room (x : Visit k) : x.v.slot x.rank < x.state.links.size :=
  (Prefix.scanned x.v x.choice (Nat.le_of_lt x.live)).room x.space x.live

abbrev Source : Method → StructuralKeys.Plan → Type
  | .start => TreeAt
  | .next => Walk
  | .key | .keep | .remove => Visit

def model (set : Bool) : (op : Method) → Keyed.Model (Source op)
  | .start => fun _ x => x.toBudget.spec (begin_ set x.v none)
      (Mutable.Cursor.openPost (begin_ set x.v) x.v 0 0 x.policy x.z x.mem)
  | .next => fun _ x => x.toBudget.spec (atRank set x.state x.v x.path none)
      (stepPost set x.state x.v x.path x.cut x.mem)
  | .key => fun _ x => x.toBudget.exact_ #[ref (x.item set),none] true
      #[ref (x.item set),ref (x.v.key x.rank)] x.mem
  | .keep => fun _ x => x.toBudget.exact_ #[some (x.item set),none] true
      #[none,some (box set ((x.state.keep x.v x.rank).image x.v x.path))] x.mem
  | .remove => fun _ x => x.toBudget.exact_ #[some (x.item set),none,none] true
      #[none,some (removed set x.v x.rank),some (box set ((x.state.take x.v x.rank).image x.v x.path))] x.mem

theorem applies (set : Bool) (op : Method) (impl : op.Impl p q set) (x : Source op plan) :
    (model set op plan x).run p q := by
  cases op with
  | start => exact opening impl x.tree
  | next => exact step impl x.state x.ready
  | key => exact x.toBudget.proved (Retain.key impl x.path x.live x.hit)
  | keep => exact x.toBudget.proved (Retain.keep impl x.path x.live x.room)
  | remove => exact x.toBudget.proved (Retain.remove impl x.path x.live x.room x.hit)

def info (set : Bool) (op : Method) : Description :=
  let visit := "A visit at the next original rank after filtering a prefix, with space for each slot link"
  let claim := "BTree.Retain."
  match op with
  | .start => ⟨claim ++ "opening",domain,"Opens a forward filter before the first rank",
      "Path allocation is refused and returns the original collection","Preserves the collection with an exact allocation receipt"⟩
  | .next => ⟨claim ++ "step",domain ++ " with a filtered prefix and a path at its end",
      "Returns the next original slot and advanced path","Exhaustion returns the original scan",
      "Preserves entries, links, path allocation and memory"⟩
  | .key => ⟨claim ++ "key",visit,"Borrows the resident key","Always returns","Preserves visit and memory"⟩
  | .keep => ⟨claim ++ "keep",visit,"Links the untouched pair to the previous survivor",
      "Always returns","Preserves entries, path and memory"⟩
  | .remove => ⟨claim ++ "remove",visit,if set then "Transfers the original key" else "Transfers the original pair",
      "Always returns","Links the vacant slot to the free list and preserves path and memory"⟩

def rule (set : Bool) (op : Method) (rs : List Record) (key : Ty) :=
  keyed rs key (info set op) (model set op) (fun p q _ => op.read p q set) (applies set op)

def registry (rs : List Record) : Registry := fun name types =>
  let set := name.startsWith "btree_set_"
  match types, methods.find? (·.name set == name) with
  | key::_, some op => some (rule set op rs key)
  | _,_ => none

end Filtering

end ViveProofs.Libraries.Authored.Catalog.Ordered
