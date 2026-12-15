-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Model

namespace ViveProofs.Libraries.Authored.Catalog.Ordered.Insertion

open Vive.Core Reference Library BTree
open StructuralKeys (Plan)

structure Input (op : Insert.Method) (key : Plan) extends Budget where
  arena : Arena
  order : arena.projection=key
  ready : Insert.Available arena
  call : Insert.Input arena op

def model (op : Insert.Method) : Keyed.Model (Input op) := fun _ x =>
  x.toBudget.spec x.call.fields (x.call.result x.policy x.mem)

theorem applies (op : Insert.Method) (g : op.Impl p q k) (x : Input op k) : (model op k x).run p q := by
  have body : op.Impl p q x.arena.projection := by rw [x.order];exact g
  exact BTree.Insert.insert body x.ready x.call

def duplicate : Insert.Method → String
  | .map .strict | .set false => "A duplicate refuses and returns the candidate"
  | .map .absent | .set true => "A duplicate releases the candidate and returns zero"
  | .map .put => "A duplicate keeps the resident key, replaces its value and releases the old value and candidate key"
  | .replace => "A duplicate transfers the original key and installs the candidate in its slot"
  | .vacant => "The ticket supplies an absent candidate, with a saved or reset leaf address"

def info (op : Insert.Method) : Description :=
  ⟨"BTree.Insert.insert","An ordered tree with its reserved pages and sparse free lists, and a ready key or valid vacant ticket",
    "Inserts at the ordered cut, preserving the other sparse addresses. " ++ duplicate op,
    "Denied growth returns the candidate and keeps any earlier reservations. A refused ticket resets its saved address",
    "Restores the page and slot invariants. A hit does not allocate and can rebalance pages during descent"⟩

def insert (op : Insert.Method) (rs : List Record) (key : Ty) :=
  keyed rs key (info op) (model op) (fun p q k => op.read p q k) (applies op)

def registry (rs : List Record) : Registry := fun name types =>
  match Insert.methods.find? (fun op => op.name==name),types with
  | some op,k::_ => some (insert op rs k)
  | _,_ => none

end ViveProofs.Libraries.Authored.Catalog.Ordered.Insertion
