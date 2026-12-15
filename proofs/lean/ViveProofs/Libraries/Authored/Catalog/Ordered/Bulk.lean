-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Model
import ViveProofs.Libraries.BTree.Append.Header

namespace ViveProofs.Libraries.Authored.Catalog.Ordered.Bulk

open Vive.Core Reference Library BTree
open StructuralKeys (Plan)

structure Input (key : Plan) extends Budget where
  trees : Relations.Trees
  order : trees.a.projection = key
  room : Append.Room trees

def model (set : Bool) : Keyed.Model Input := fun _ x =>
  x.toBudget.spec (Append.inputs set x.trees.a x.trees.b) (Append.answer set x.trees x.policy x.mem)

theorem applies (set : Bool) (g : Append.Impl p q key set) (x : Input key) : (model set key x).run p q := by
  have body : Append.Impl p q x.trees.a.projection set := by rw [x.order];exact g
  exact Append.join set body x.room

def info : Description :=
  ⟨"BTree.Append.join","Two ordered trees with space for consuming paths and a reusable second arena",
    "Combines both inputs, selecting the second binding on ties, and empties the second tree",
    "An overflowing sum or refused reservation returns both inputs untouched",
    "Empty cases avoid allocation. A merge releases displaced first pairs in order and recycles the second storage"⟩

def rule (set : Bool) (rs : List Record) (key : Ty) :=
  keyed rs key info (model set) (fun p q k => Append.read p q k set) (applies set)

def registry (rs : List Record) : Registry := fun name types =>
  match types with
  | [] => none
  | key::_ =>
    if name == Append.name false then some (rule false rs key)
    else if name == Append.name true then some (rule true rs key) else none

end ViveProofs.Libraries.Authored.Catalog.Ordered.Bulk
