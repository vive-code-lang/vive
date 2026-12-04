-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Projection.History
import ViveProofs.Libraries.BTree.Into.Projection.Size
import ViveProofs.Libraries.BTree.Into.Projection.Reuse

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Projection

inductive Method where
  | create (mode : Mode) | count (set : Bool) | next (mode : Mode) (back : Bool)
  | pairs | recycle | release (set : Bool) | drop (set : Bool)
  | makeSet | clearSet | reuseSet | lenSet | readSet | empty_ (set : Bool)
  deriving DecidableEq

def methods : List Method := [.create .keys,.create .values,.create .set,.count false,.count true,
  .next .keys false,.next .keys true,.next .values false,.next .values true,.next .set false,.next .set true,
  .pairs,.recycle,.release false,.release true,.drop false,.drop true,.makeSet,.clearSet,.reuseSet,.lenSet,.readSet,
  .empty_ true,.empty_ false]

theorem Method.listed (m : Method) : m ∈ methods := by
  cases m with
  | next a b => cases a <;> cases b <;> simp [methods]
  | create a => cases a <;> simp [methods]
  | count b | release b | drop b | empty_ b => cases b <;> simp [methods]
  | _ => simp [methods]

def Mode.prefix_ : Mode → String
  | .keys => "btree_into_keys"
  | .values => "btree_into_values"
  | .set => "btree_set_into"

def view (set : Bool) := if set then "btree_set_into" else "btree_into_projection"

def select (p : Checked) (q : CheckedProc) (b : Bool) : (mode : Mode) → Option (Impl mode p b q)
  | .keys => Next.inspect p q false b
  | .values => Next.inspect p q true b
  | .set => SetNext.inspect p q b

namespace Method

def name : Method → String
  | .create .set => "btree_set_into_iter"
  | .create mode => mode.prefix_
  | .count set => view set ++ "_len"
  | .next mode b => mode.prefix_ ++ (if b then "_next_back" else "_next")
  | .pairs => "btree_into_projection_pairs"
  | .recycle => "btree_set_into_reuse_empty"
  | .release set => view set ++ "_release_empty"
  | .drop set => view set ++ "_drop"
  | .makeSet => "btree_set_init"
  | .clearSet => "btree_set_clear"
  | .reuseSet => "btree_set_clear_reuse"
  | .lenSet => "btree_set_len"
  | .readSet => "btree_set_read_len"
  | .empty_ set => if set then "btree_set_is_empty" else "btree_is_empty"

def isSet : Method → Bool
  | .create mode | .next mode _ => decide (mode = .set)
  | .count set | .release set | .drop set | .empty_ set => set
  | .pairs => false
  | _ => true

def Impl (p : Checked) (q : CheckedProc) : Method → Type
  | .create mode => Create.Layout p q (decide (mode = .set))
  | .count _ | .lenSet => Count.Layout p q
  | .next mode b => Projection.Impl mode p b q
  | .pairs => PLift (Body q Pairs.code 0)
  | .recycle => Recycle.Layout p q
  | .release _ => Release.Layout p q
  | .drop _ => Dispose.Layout p q
  | .makeSet => CreateSet.Layout p q
  | .clearSet => ClearSet.Layout p q
  | .reuseSet => ClearSet.Reusable p q
  | .readSet => Size.Layout p q
  | .empty_ s => IsEmpty.Layout p q s

def read (p : Checked) (q : CheckedProc) : (op : Method) → Option (Impl p q op)
  | .create mode => Create.inspect p q (decide (mode = .set))
  | .count _ | .lenSet => Count.inspect p q
  | .next mode b => select p q b mode
  | .pairs => body? q Pairs.code 0
  | .recycle => Recycle.inspect p q
  | .release _ => Release.inspect p q
  | .drop _ => Dispose.inspect p q
  | .makeSet => CreateSet.inspect p q
  | .clearSet => ClearSet.inspect p q
  | .reuseSet => ClearSet.reusable p q
  | .readSet => Size.inspect p q
  | .empty_ s => IsEmpty.inspect p q s

end Method

end Projection

end Into

end ViveProofs.Libraries.BTree
