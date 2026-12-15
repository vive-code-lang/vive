-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Map.Meaning
import ViveProofs.Libraries.BTree.Entry.Ticket.Recover

namespace ViveProofs.Libraries.BTree.Insert.Vacant

open Vive.Core Reference Library IndexedSort Pages
variable {v : Arena} {x : Entry.Needle v}

/-- A saved address is used only if the original leaf has
    space. Refusal clears the address so retry uses search. -/
structure Ticket (x : Entry.Needle v) (a i : Nat) : Prop where
  ready : Available v
  absent : x.rank=none
  where_ : a=0 ∨ (Extent v.nodes a ∧ (v.nodes.map a<9 →
    ∃ t h s, Stock v t h s ∧ Hole v.nodes a i (h+1) t x.place))

theorem Ticket.direct (ticket : Ticket x a i) (on : a≠0) (spare : v.n<v.cells.size) (small : v.nodes.map a<9) :
    Selection x pol m v (some (.leaf a i)) m := by
  obtain ⟨t,h,s,stock,hole⟩ := (ticket.where_.resolve_left on).2 small
  have same : Completed v.nodes v.nodes t t h h s := ⟨stock.root,.inl rfl,rfl,.refl stock.pool⟩
  have point : Located x v.nodes (h+1) 0 t (.leaf a i) := .put ticket.absent (Nat.zero_add _).symm hole
  have hit := Selection.prepared (pol:=pol) (m:=m) (.spare spare) stock same point
  have eq : arena v v.nodes v.words t.addr s=v := by
    unfold arena
    rw [stock.addr,←stock.top,←stock.free]
  rwa [eq] at hit

def input (x : Entry.Needle v) (a i : Nat) (val : Value) := #[some (Entry.Ticket.vacant x a i),some val,none]
def reset (u : Arena) (i : Nat) (k : Value) := Value.record [u.object,.word 0,.word i.toUInt64,k]
def output (ok : Bool) (u : Arena) (i : Nat) (key val : Value) :=
  if ok then #[none,none,some u.object] else #[some (reset u i key),some val,none]
def status (ok : Bool) := if ok then Map.Status.added else .denied
def post (x : Entry.Needle v) (i : Nat) (val : Value) (pol : RunPolicy) (m : Memory) : Post :=
  fun ok ys after => ∃ u, ys=output ok u i x.needle val ∧ Map.Outcome x val pol m .strict (status ok) u after

theorem replay (ticket : Ticket x a i) (fail : Map.Outcome x val pol m .strict .denied u after) :
    ∃ y : Entry.Needle u, y.needle=x.needle ∧ y.place=x.place ∧ Ticket y 0 i := by
  obtain ⟨same,ready⟩ := fail.refusal.2.2.denial ticket.ready
  have binds : Bindings v.toStore u.toStore := by rw [same];exact .refl _
  exact ⟨binds.needle x,rfl,rfl,ready,ticket.absent,.inl rfl⟩

end ViveProofs.Libraries.BTree.Insert.Vacant
