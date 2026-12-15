-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Model

namespace ViveProofs.Libraries.Authored.Catalog.Ordered

open Vive.Core Reference Library BTree
open StructuralKeys (Plan)
open IndexedSort (Post)

namespace Lookup

structure Input (k : Plan) extends TreeAt k where
  key : BTree.Query v

def model (op : BTree.Op) : Keyed.Model Input := fun _ x =>
  x.toBudget.spec (op.args x.key none) fun ok vals m =>
    ∃ rank : Option Nat, (∀ i, rank = some i ↔ op.selects x.key i) ∧ ok = rank.isSome ∧
      vals = op.args x.key (rank.map (op.result x.v.toStore)) ∧ m = x.mem

def info (op : BTree.Op) : Description :=
  let which := if op.hasFlags then "the closest eligible rank in the chosen direction" else "the unique equal rank"
  let part := match op with
    | .pair | .bound => "pair"
    | .member | .setBound => "key"
    | .value | .copy => "payload"
  let action := if op == .copy then "Copies" else "Borrows"
  ⟨"BTree.Op.correct",domain ++ " and valid needle", action ++ " the resident " ++ part ++ " at " ++ which,absent,keep⟩

def named (op : BTree.Op) (rs : List Record) (key : Ty) :=
  keyed rs key (info op) (model op) (fun p q k => op.read p q k) fun {p q _} w x => by
    have g : op.Impl p q x.v.projection := by rw [x.order]; exact w
    obtain ⟨n,r,eq,ran⟩ := op.correct (pol:=x.policy) (m:=x.mem) g x.valid x.key
    exact ⟨n,_,_,_,ran,r,eq,rfl,rfl,rfl⟩

def edge (set last : Bool) : Keyed.Model TreeAt := fun _ x =>
  x.toBudget.exact_ (Edge.params set x.v none) (Edge.rank x.v last).isSome
    (Edge.params set x.v (Edge.output set x.v last)) x.mem

def endName (set last : Bool) (rs : List Record) (key : Ty) :=
  let info : Description := ⟨"BTree.Edge.Header.correct",domain,"Borrows the selected first or last resident",absent,keep⟩
  keyed rs key info (edge set last) (fun p q _ => Edge.header? rs p q set last)
    fun w x => x.toBudget.proved (w.correct x.v x.valid)

def registry (rs : List Record) : Registry := fun name tys =>
  let choices : List BTree.Op := [.pair,.value,.copy,.member,.bound,.setBound]
  let ends := [(false,false),(false,true),(true,false),(true,true)]
  match tys, choices.find? (·.name == name), ends.find? (fun (s,b) => Edge.name s b == name) with
  | key::_, some op, _ => some (named op rs key)
  | key::_, _, some (s,b) => some (endName s b rs key)
  | _, _, _ => none

end Lookup

end ViveProofs.Libraries.Authored.Catalog.Ordered
