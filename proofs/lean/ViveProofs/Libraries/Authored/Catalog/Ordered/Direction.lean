-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Lookup

namespace ViveProofs.Libraries.Authored.Catalog.Ordered

open Vive.Core Reference Library BTree
open StructuralKeys (Plan)
open IndexedSort (Post)

namespace Direction

open BTree.Cursor
open Traversal

structure StartAt (k : Plan) extends TreeAt k where
  dir : UInt64

structure Position (k : Plan) extends StartAt k where
  rank : Nat
  tape : Tape
  valid_ : Traversal.Prepared v dir tape rank

abbrev Source : Cursor.Method → Plan → Type
  | .start => StartAt
  | .seek => Lookup.Input
  | .empty => TreeAt
  | _ => Position

def initial (x : TreeAt k) (needle : Open.Needle) (dir : UInt64) (cut : Nat → Prop) : Requirement :=
  x.toBudget.spec (Open.args x.v needle dir 0 none) fun ok dst m =>
    ∃ i out, cut i ∧ ok = out.isSome ∧ dst = Open.args x.v needle dir i out ∧
      Acquired x.v dir i x.policy (needed x.v x.z) x.mem out m

def Position.args (x : Position k) (out : Option Value) := Cursor.args x.v x.dir x.rank x.tape out
def model : (op : Cursor.Method) → Keyed.Model (Source op)
  | .start => fun _ x => initial x.toTreeAt none x.dir (· = first x.dir 0 x.v.n)
  | .seek => fun _ x => initial x.toTreeAt (some (x.key.needle,x.key.exclusive)) x.key.reverse x.key.Cut
  | .empty => fun _ x => x.toBudget.exact_ (Empty.args x.v none) true
      (Empty.args x.v (some (image x.v 0 x.v.n (Empty.fresh_ x.mem)))) (Resident.KeySort.Planning.identity x.mem)
  | .peek => fun _ x => x.toBudget.exact_ (x.args none) (visit x.v x.dir x.rank).isSome
      (x.args (Cursor.output x.v x.dir x.rank)) x.mem
  | .next => fun _ x => x.toBudget.spec (x.args none) fun ok vals m =>
      let i := after x.v x.dir x.rank
      ∃ t, ok = (visit x.v x.dir x.rank).isSome ∧ m = x.mem ∧
        vals = Cursor.args x.v x.dir i t (Cursor.output x.v x.dir x.rank) ∧
        Traversal.Prepared x.v x.dir t i ∧ x.tape.path.Same t.path ∧ (visit x.v x.dir x.rank = none → t = x.tape)
  | .clone => fun _ x => x.toBudget.spec (x.args none) fun ok vals m =>
      ∃ out, ok = out.isSome ∧ vals = x.args (Clone.result x.v x.dir x.rank out) ∧
        Clone.Spec x.v x.dir x.rank x.tape x.policy x.mem out m

theorem applies (op : Cursor.Method) (w : op.Impl p q k) (x : Source op k) : (model op k x).run p q := by
  cases op with
  | start =>
    have g : Open.Layout p q x.v.projection false := by rw [x.order]; exact w
    obtain ⟨n,_,_,ran,spec⟩ := Open.start (pol:=x.policy) (m:=x.mem) g x.v x.dir x.tree
    exact ⟨n,_,_,_,ran,_,_,rfl,rfl,rfl,spec⟩
  | seek =>
    have g : Open.Layout p q x.v.projection true := by rw [x.order]; exact w
    obtain ⟨i,pos⟩ := x.key.exists_cut
    obtain ⟨n,_,_,ran,spec⟩ := Open.seek (pol:=x.policy) (m:=x.mem) g x.key pos x.tree
    exact ⟨n,_,_,_,ran,i,_,pos,rfl,rfl,spec⟩
  | empty => exact x.toBudget.proved (Empty.worker w x.v)
  | peek => exact x.toBudget.proved (Peek.worker w x.v x.dir x.tape x.valid_.bound)
  | next =>
    obtain ⟨n,t,ran,pos⟩ := Next.worker (pol:=x.policy) (m:=x.mem) w x.v x.dir x.rank x.tape x.valid_
    exact ⟨n,_,_,_,ran,t,rfl,rfl,rfl,pos⟩
  | clone =>
    obtain ⟨n,t,_,ran,spec⟩ := Clone.worker (pol:=x.policy) (m:=x.mem) w x.v x.dir x.rank x.tape x.valid_
    exact ⟨n,_,_,_,ran,t,rfl,rfl,spec⟩

def info (op : Cursor.Method) : Description :=
  let live_ := domain ++ " and a prepared directional stack"
  let grant_ := "The complete map persists, with exact allocation receipts"
  let claim := "BTree.Cursor."
  match op with
  | .start => ⟨claim ++ "Open.start",domain,"Starts at the selected endpoint",alloc,grant_⟩
  | .seek => ⟨claim ++ "Open.seek",domain ++ " and valid needle","Starts at the selected key bound",alloc,grant_⟩
  | .empty => ⟨claim ++ "Empty.worker",domain,"Creates an exhausted cursor with an empty stack",total,grant_⟩
  | .peek => ⟨claim ++ "Peek.worker",live_,"Borrows the next original pair and preserves the cursor",absent,keep⟩
  | .next => ⟨claim ++ "Next.worker",live_,"Borrows the next original pair and advances in its direction",absent,keep⟩
  | .clone => ⟨claim ++ "Clone.worker",live_,"Copies the live path and position, or creates an exhausted cursor",alloc,grant_⟩

def rule (op : Cursor.Method) (rs : List Record) (ty : Ty) :=
  keyed rs ty (info op) (model op) (fun p q pr => op.read p q pr) (applies op)

def registry (rs : List Record) : Registry := fun name tys =>
  match tys, Cursor.methods.find? (·.name == name) with
  | k::_,some m => some (rule m rs k)
  | _,_ => none

end Direction

end ViveProofs.Libraries.Authored.Catalog.Ordered
