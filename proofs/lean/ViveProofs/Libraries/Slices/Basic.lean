-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Region

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

inductive Basic where
  | region | get | empty | first | last
  | atIndex | splitFirst | splitLast
  | vector | whole
  deriving DecidableEq

namespace Basic

def all : List Basic := [.vector,.whole,.region,.get,.empty,.first,.last,.atIndex,.splitFirst,.splitLast]

def name : Basic → String
  | .region => "slice_sub"
  | .get => "slice_get"
  | .empty => "slice_is_empty"
  | .first => "slice_first"
  | .last => "slice_last"
  | .atIndex => "slice_split_at"
  | .splitFirst => "slice_split_first"
  | .splitLast => "slice_split_last"
  | .vector => "vector_slice"
  | .whole => "vector_as_slice"

def signature (t : Ty) : Basic → List Ty
  | .region => [.slice t,.word,.word,.slice t]
  | .get => [.slice t,.word,.ref t]
  | .empty => [.slice t,.boolean]
  | .first => [.slice t,.ref t]
  | .last => [.slice t,.ref t]
  | .atIndex => [.slice t,.word,.slice t,.slice t]
  | .splitFirst => [.slice t,.ref t,.slice t]
  | .splitLast => [.slice t,.ref t,.slice t]
  | .vector => [.ref (.buf t),.word,.word,.slice t]
  | .whole => [.ref (.buf t),.slice t]

/-- Contracts quantify the complete caller-visible state after any
    sufficient execution budget, including both output slots of a split. -/
def contract (p : Checked) (q : CheckedProc) (op : Basic) : Prop := ∀ (pol : RunPolicy) (m : Memory) (v : View),
  match op with
  | .region | .vector => ∀ src lo hi, v.Origin src → lo < UInt64.size → hi < UInt64.size →
    Publishes p pol q m (Region.args src lo hi) (Region.bounds v lo hi)
  | .whole => ∀ src, v.Origin src → Publishes p pol q m (Region.unbounded src) v.slot
  | .get => ∀ i, i < UInt64.size → Publishes p pol q m (Item.indexed v i) (v.item? i)
  | .empty => Decides p pol q m (Item.args v) (v.n = 0)
  | .first => Publishes p pol q m (Item.args v) (v.item? 0)
  | .last => Publishes p pol q m (Item.args v) (v.item? (v.n-1))
  | .atIndex => ∀ i, i < UInt64.size → Publishes p pol q m (Split.args v i) (Split.middle v i)
  | .splitFirst => Publishes p pol q m (Split.pair v) (Split.head v)
  | .splitLast => Publishes p pol q m (Split.pair v) (Split.tail v)

private def derived (sound : CheckedRule c p q → P) : Option (PLift P) :=
  (c.certify? p q).map fun checked => ⟨sound checked⟩

/-- Region constructors accept either origin. Other readers use the
    decision tree for a shared slice descriptor. -/
def inspect (p : Checked) (q : CheckedProc) : (op : Basic) → Option (PLift (op.contract p q))
  | .region | .vector => (body? q Region.code 1).map fun g => ⟨fun _ _ _ _ _ _ => Region.sub g.down⟩
  | .whole => (body? q Region.wholeBody 0).map fun g => ⟨fun _ _ _ _ => Region.whole g.down⟩
  | .get => derived fun g _ _ _ _ fit => Item.get g fit
  | .empty => derived fun g _ _ _ => Item.empty g
  | .first => derived fun g _ _ _ => Item.first g
  | .last => derived fun g _ _ _ => Item.last g
  | .atIndex => derived fun g _ _ _ _ fit => Split.split g fit
  | .splitFirst => derived fun g _ _ _ => Split.first g
  | .splitLast => derived fun g _ _ _ => Split.last g

end Basic

end ViveProofs.Libraries.Slices
