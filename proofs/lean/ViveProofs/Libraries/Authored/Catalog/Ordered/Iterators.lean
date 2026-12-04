-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Shared
import ViveProofs.Libraries.BTree.Shared.Method

namespace ViveProofs.Libraries.Authored.Catalog.Ordered

open Vive.Core Reference Library BTree
open StructuralKeys (Plan)
open IndexedSort (Post)

namespace Iterators

open BTree.Range BTree.Shared.Iter
open Ordered.Shared (Position)

abbrev Source : BTree.Shared.Iter.Method → Plan → Type
  | .new => TreeAt
  | _ => Position

def step (f : Form) (x : Position k) (b : Bool) :=
  x.toBudget.spec (values f x.v x.cut x.paths none) fun ok dst m =>
    let y := x.cut.next b
    ∃ out, ok = decide x.cut.live ∧ dst = values f x.v y out (pick f x.v x.cut b) ∧
      m = x.mem ∧ Range.Ready x.v y out ∧ Shift.Update x.paths out x.cut b

def model (f : Form) : (op : BTree.Shared.Iter.Method) → Keyed.Model (Source op)
  | .new => fun _ x => x.toBudget.spec (inputs f x.v none) fun ok dst m =>
      ∃ t, ok = t.isSome ∧ dst = inputs f x.v t ∧ AcquiredBoth x.v (All.whole x.v) x.policy x.mem (Traversal.needed x.v x.z) t m
  | .count => fun _ x => x.toBudget.spec (values f x.v x.cut x.paths none) fun ok dst m =>
      ok = true ∧ dst = values f x.v x.cut x.paths (IndexedSort.reg x.cut.length) ∧ m = x.mem
  | .clone => fun _ x => x.toBudget.spec (values f x.v x.cut x.paths none) fun ok dst m =>
      ∃ t, ok = t.isSome ∧ dst = values f x.v x.cut x.paths (BTree.Shared.Iter.output f x.v x.cut t) ∧
        Clone.Response x.v x.cut x.paths x.policy x.mem t m
  | .front => fun _ x => step f x false
  | .back => fun _ x => step f x true

theorem advance (w : Impl p q f (end_ b)) (x : Position k) : (step f x b).run p q := by
  obtain ⟨n,t,ran,spec⟩ := next (pol:=x.policy) (m:=x.mem) w x.ready
  exact ⟨n,_,_,_,ran,t,rfl,rfl,rfl,spec⟩

theorem applies (f : Form) (op : BTree.Shared.Iter.Method) (w : Impl p q f op) (x : Source op k) : (model f op k x).run p q := by
  cases op with
  | new =>
    obtain ⟨n,t,_,ran,spec⟩ := create (pol:=x.policy) (m:=x.mem) w x.tree
    exact ⟨n,_,_,_,ran,t,rfl,rfl,spec⟩
  | count =>
    obtain ⟨n,ran⟩ := count (pol:=x.policy) (m:=x.mem) w x.v x.cut x.paths
    exact ⟨n,_,_,_,ran,rfl,rfl,rfl⟩
  | clone =>
    obtain ⟨n,t,_,ran,spec⟩ := clone (pol:=x.policy) (m:=x.mem) w x.ready
    exact ⟨n,_,_,_,ran,t,rfl,rfl,spec⟩
  | front => exact advance w x
  | back => exact advance w x

def info (f : Form) (op : BTree.Shared.Iter.Method) : Description :=
  let live_ := domain ++ " and prepared range stacks with exact remaining count"
  let frame := "Preserves the map, retires the first path on a second allocation denial"
  let part := match f with
    | .map => "pair"
    | .set | .keys => "key"
    | .values => "payload"
  let claim := "BTree.Shared.Iter."
  match op with
  | .new => ⟨claim ++ "create",domain,"Opens the whole map with its resident count",alloc,frame⟩
  | .count => ⟨claim ++ "count",live_,"Returns the exact unread count","Always returns",keep⟩
  | .front | .back => ⟨claim ++ "next",live_,"Borrows the resident " ++ part ++ " and advances the designated end once",absent,keep⟩
  | .clone => ⟨claim ++ "clone",live_,"Copies both paths and count, preserving the original",alloc,frame⟩

def rule (f : Form) (op : BTree.Shared.Iter.Method) (rs : List Record) (ty : Ty) :=
  keyed rs ty (info f op) (model f op) (fun p q _ => BTree.Shared.Iter.inspect p q f op) (applies f op)

end Iterators

end ViveProofs.Libraries.Authored.Catalog.Ordered
