-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Ticket.Ordinary
import ViveProofs.Libraries.BTree.Entry.Ticket.Close
import ViveProofs.Libraries.BTree.Entry.Ticket.Exchange
import ViveProofs.Libraries.BTree.Entry.Has
import ViveProofs.Libraries.BTree.Header

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

open FrameOccupancy.Composition

inductive Method where | contains | containsSet | recover | entry | occupied | vacant | exchange deriving DecidableEq

def methods : List Method := [.contains,.containsSet,.recover,.entry,.occupied,.vacant,.exchange]
theorem Method.listed (x : Method) : x ∈ methods := by cases x <;> simp [methods]

def Method.name : Method → String
  | .contains => "btree_contains"
  | .containsSet => "btree_set_contains"
  | .recover => "btree_entry_recover_key"
  | .entry => "btree_entry"
  | .exchange => "btree_replace_or_vacant"
  | .occupied => "btree_occupied_close"
  | .vacant => "btree_vacant_close"

def Method.Impl (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Method → Type
  | .contains => Has.Layout p q key
  | .containsSet => Has.Set.Layout p q key
  | .recover => Ticket.Layout p q key
  | .entry => Ticket.Ordinary.Layout p q key
  | .exchange => Ticket.Exchange.Layout p q key
  | .occupied => Ticket.Occupied.Layout p q
  | .vacant => PLift (Ticket.Vacant.Layout q)

def Method.read (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : (op : Method) → Option (op.Impl p q key)
  | .contains => Has.inspect p q key
  | .containsSet => Has.Set.inspect p q key
  | .recover => Ticket.inspect p q key
  | .entry => Ticket.Ordinary.inspect p q key
  | .exchange => Ticket.Exchange.inspect p q key
  | .occupied => Ticket.Occupied.inspect p q
  | .vacant => body? q Ticket.Vacant.code 2

def Method.index : Method → Nat
  | .occupied => 2
  | .vacant => 1
  | _ => 0

def hasShape (op : Method) (rs : List Record) (s : Schema rs) (map : Ty) (args : List Ty) :=
  let held := fun t => match layout rs t with | .product [m,.word,k] => m==s.mapTy && k==s.keyTy | _ => false
  let absent := fun t => match layout rs t with | .product [m,.word,.word,k] => m==s.mapTy && k==s.keyTy | _ => false
  match op,args with
  | .contains,[.ref m,.ref k,.word] | .containsSet,[.ref m,.ref k,.word] => m==map && k==s.keyTy
  | .exchange,[m,k,d,b] => m==map && k==s.keyTy && d==s.keyTy && absent b
  | .occupied,[t,v,m] => held t && v==s.valueTy && m==map
  | .vacant,[t,m,k] => absent t && k==s.keyTy && m==map
  | .entry,[m,k,a,v,b] | .recover,[m,k,a,v,b] => m==map && k==s.keyTy && held a && v==s.valueTy && absent b
  | _,_ => false

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) where
  schema : Schema rs
  root : Ty
  receiver : schema.Receiver (op == .containsSet) root
  params : hasShape op rs schema root (q.decl.args.map (·.ty))
  worker : op.Impl p q schema.projection

def header? (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) : Option (Header rs p q op) := do
  let ts := q.decl.args.map (·.ty)
  let receiver ← ts[op.index]?
  let m := match receiver with | .ref ty => ty | ty => ty
  let s ← Schema.receiver? rs p (op == .containsSet) m
  if eq : hasShape op rs s.val m ts then
    return ⟨s.val,m,s.property,eq,← op.read p q s.val.projection⟩
  else none

def reader (op : Method) : Resident.Reader :=
  ⟨op.name,fun rs p q => Header rs p q op,fun rs p q => header? rs p q op⟩

end Entry

end ViveProofs.Libraries.BTree
