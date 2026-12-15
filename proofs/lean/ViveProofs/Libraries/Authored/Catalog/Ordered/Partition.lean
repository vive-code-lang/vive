-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Model
import ViveProofs.Libraries.BTree.Divide.Header

namespace ViveProofs.Libraries.Authored.Catalog.Ordered.Partition

open Vive.Core Reference Library BTree
open StructuralKeys (Plan)

structure Input (key : Plan) extends Budget where
  arena : Arena
  order : arena.projection=key
  ready : Insert.Available arena
  query : Entry.Needle arena

def model (set : Bool) : Keyed.Model Input := fun _ x =>
  x.toBudget.spec (Divide.args set x.query x.arena none) (Divide.post set x.query x.policy x.mem)

theorem applies (set : Bool) (g : Divide.Impl p q key set) (x : Input key) : (model set key x).run p q := by
  have body : Divide.Impl p q x.arena.projection set := by rw [x.order];exact g
  exact Divide.split set body x.query x.ready

def info : Description :=
  ⟨"BTree.Divide.split","An ordered tree with its reserved pages and sparse free lists, and a ready query key",
    "Keeps bindings below the query in the receiver and returns all others in their original order",
    "Refused allocation leaves the receiver untouched, the output absent and the held element count unchanged",
    "The smaller side moves into dense slots. Both results retain their page and free-list invariants"⟩

def rule (set : Bool) (rs : List Record) (key : Ty) :=
  keyed rs key info (model set) (fun p q k => Divide.read p q k set) (applies set)

def registry (rs : List Record) : Registry := fun name types =>
  match types with
  | [] => none
  | key::_ =>
    if name==Divide.name false then some (rule false rs key)
    else if name==Divide.name true then some (rule true rs key) else none

end ViveProofs.Libraries.Authored.Catalog.Ordered.Partition
