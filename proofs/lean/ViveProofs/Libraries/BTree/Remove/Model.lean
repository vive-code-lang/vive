-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Delete.Empty
import ViveProofs.Libraries.BTree.Pages.TransferSlot
import ViveProofs.Libraries.BTree.Pages.Missed
import ViveProofs.Libraries.BTree.Header

namespace ViveProofs.Libraries.BTree.Remove

open Vive.Core Reference Library IndexedSort

inductive Kind where
  | pair | value | key
  deriving DecidableEq

namespace Kind

def name : Kind → String
  | .pair => "btree_remove_entry"
  | .value => "btree_remove"
  | .key => "btree_set_take"

def set : Kind → Bool
  | .key => true
  | _ => false

def item (k : Kind) (v : Arena) (i : Nat) :=
  match k with
  | .pair => v.pair i
  | .value => v.value i
  | .key => v.key i

def memory (k : Kind) (v : Arena) (rank : Option Nat) (m : Memory) : Memory :=
  match k,rank with
  | .value,some i => release (v.key i) m
  | _,_ => m

end Kind

variable {v : Arena}

/-- The search rank is determined by the declared key order.
    A miss preserves each binding, but may rebalance the index. -/
inductive Outcome (x : Entry.Needle v) : Bool → Arena → Prop where
  | miss (absent : x.rank=none) (kept : Pages.Missed v out) : Outcome x false out
  | hit (found : x.rank=some i) (taken : Pages.Taken v out i) : Outcome x true out

def fields (k : Kind) (v : Arena) (key : Value) (item : Option Value) :=
  #[some (if k.set then v.set else v.object),ref key,item]

def post (k : Kind) (x : Entry.Needle v) (m : Memory) : Post := fun b ys after =>
  ∃ out, ys=fields k out x.needle (x.rank.map (k.item v)) ∧ after=k.memory v x.rank m ∧ Outcome x b out

def answer (k : Kind) (v : Arena) (key : Value) (m : Memory) : Post := fun b ys after =>
  ∃ x : Entry.Needle v, x.needle=key ∧ post k x m b ys after

end ViveProofs.Libraries.BTree.Remove
