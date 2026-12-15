-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Direction
import ViveProofs.Libraries.BTree.Retain.Finish.Header
import ViveProofs.Libraries.BTree.Retain.Edit.Header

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

namespace Editable

open BTree.Retain.Edit

structure Change (k : StructuralKeys.Plan) extends Visit k where
  value : Value

def held (x : Visit k) := Edit.ticket x.state x.v x.path x.rank

abbrev Input : Edit.Method → StructuralKeys.Plan → Type
  | .next => Walk
  | .key | .remove => Visit
  | .keep => Change

def model : (op : Edit.Method) → Keyed.Model (Input op)
  | .next => fun _ x => x.toBudget.spec (Next.args x.state x.v x.path none)
      (Next.post x.state x.v x.path x.cut x.mem)
  | .key => fun _ x => x.toBudget.exact_ #[ref (held x),none] true #[ref (held x),ref (x.v.key x.rank)] x.mem
  | .keep => fun _ x => x.toBudget.exact_ #[some (held x.toVisit),some x.value,none] true
      #[none,none,some ((x.state.save x.v x.rank x.value).image x.v x.path)] x.mem
  | .remove => fun _ x => x.toBudget.exact_ #[some (held x),none,none] true
      #[none,some (x.v.key x.rank),some ((x.state.take x.v x.rank).image x.v x.path)] x.mem

theorem applies (op : Edit.Method) (impl : op.Impl p q) (x : Input op plan) :
    (model op plan x).run p q := by
  cases op with
  | next =>
    exact Next.worker impl x.state x.ready
      (fun live => (Prefix.scanned x.v x.choice (Nat.le_of_lt live)).holds live (Nat.le_refl _))
  | key => exact x.toBudget.proved (Edit.Key.worker impl x.state x.v x.path x.rank)
  | keep =>
    exact x.toBudget.proved (Edit.Keep.worker impl x.path (Prefix.scanned x.v x.choice (Nat.le_of_lt x.live))
      x.live x.space x.value)
  | remove => exact x.toBudget.proved (Remove.worker impl x.path x.live x.room)

def info (op : Edit.Method) : Description :=
  let visit := "A visit holding the next original key and its vacant slot after filtering a prefix, with space for each slot link"
  let claim := "BTree.Retain.Edit."
  match op with
  | .next => ⟨claim ++ "Next.worker",domain ++ " with a filtered prefix and a path at its end",
      "Transfers the original value and holds the key with its vacant slot","Exhaustion returns the original scan",
      "Advances the path and preserves its allocation and memory"⟩
  | .key => ⟨claim ++ "Key.worker",visit,"Borrows the held key","Always returns","Preserves visit and memory"⟩
  | .keep => ⟨claim ++ "Keep.worker",visit ++ " and a replacement value","Restores the key with the supplied value",
      "Always returns","Links the original slot to the previous survivor and preserves path and memory"⟩
  | .remove => ⟨claim ++ "Remove.worker",visit,"Transfers the held key","Always returns",
      "Links the vacant slot to the free list and preserves path and memory"⟩

def rule (op : Edit.Method) (rs : List Record) (key : Ty) :=
  keyed rs key (info op) (model op) (fun p q _ => op.read p q) (applies op)

end Editable

structure Completing (plan : StructuralKeys.Plan) extends Walk plan where
  room : Finish.Enough v choice cut

def completion (set : Bool) : Keyed.Model Completing := fun _ x =>
  x.toBudget.spec (Finish.args set x.v x.choice x.cut x.path) (Finish.post set x.v x.choice x.cut x.path x.mem)

theorem completed (set : Bool) (impl : Finish.Impl p q set) (x : Completing plan) :
    (completion set plan x).run p q := Finish.finish set impl x.valid x.ready x.room

def completeRule (set : Bool) (rs : List Record) (key : Ty) :=
  let desc : Description := ⟨"BTree.Retain.Finish.finish",
    "A filtered prefix ending at a valid path, with reserved link and node space if a key was removed",
    "Returns an ordered collection with the chosen survivors and untouched suffix",
    "Always returns","Rebuilds in place only after removal and releases the path"⟩
  keyed rs key desc (completion set) (fun p q _ => Finish.read p q set) (completed set)

def registry (rs : List Record) : Registry := fun name types =>
  let set := name.startsWith "btree_set_"
  match types, methods.find? (·.name set == name) with
  | key::_, some op => some (rule set op rs key)
  | key::_, none =>
    if name == Finish.name set then some (completeRule set rs key)
    else (Edit.methods.find? (·.name == name)).map fun op => Editable.rule op rs key
  | [],_ => none

end Filtering

end ViveProofs.Libraries.Authored.Catalog.Ordered
