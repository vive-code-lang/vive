-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.LeafResult
import ViveProofs.Libraries.BTree.Pages.Ascend
import ViveProofs.Libraries.BTree.Pages.Prepare.Worker

namespace ViveProofs.Libraries.BTree.Pages.Extreme

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

def code (erase prepare : String) : List Instr :=
  [.step (.set 5 (.reg 1)) 1 1,
   .step (.load 6 0 (.reg 5)) 2 15,
   .step (.select .eq 7 (.reg 2) (.lit 0) (.lit 0) (.reg 6)) 3 3,
   .step (.bin .add 9 (.reg 5) (.lit 10)) 4 4,
   .step (.load 8 0 (.reg 9)) 5 15,
   .step (.cmp .eq (.reg 8) (.lit 0)) 6 11,
   .step (.bin .sub 10 (.reg 7) (.reg 2)) 7 7,
   .step (.clear 11) 8 8,
   .step (.call erase [] [0, 5, 10, 11] []) 9 15,
   .step (.set 4 (.reg 11)) 10 10,
   .ret true,
   .step (.clear 12) 12 12,
   .step (.call prepare [] [0, 5, 7, 3, 12] []) 13 15,
   .step (.set 5 (.reg 12)) 14 14,
   .jump 1,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  erase : Target p
  prepare : Target p
  leaf : Leaf.Layout p erase.proc
  branch : Prepare.Layout p prepare.proc
  body : Body q (code erase.name prepare.name) 8

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let a ← target p q 8
  let b ← target p q 12
  return ⟨a,b,← Leaf.inspect p a.proc,← Prepare.inspect p b.proc,(← body? q (code a.name b.name) 8).down⟩

def index (last : Bool) (xs : List Nat) := if last then xs.length-1 else 0
def pos (last : Bool) (r : Row) := if last then r.count else 0

def args (w : Indices) (root : Nat) (last : Bool) (free : Nat) := Prepare.args w root last.toNat free
def fields (w : Indices) (root : Nat) (last : Bool) (head slot : Nat) := Prepare.fields w root last.toNat head slot
def state (w : Indices) (root : Nat) (last : Bool) (free addr : Nat) (s : Bank) :=
  (Prepare.bank w root last.toNat free s).set 5 (reg addr)

def post (root : Nat) (last : Bool) (w : Indices) (t : Part) (h free : Nat) (m : Memory) : Post := fun b ys after =>
  ∃ (u : Indices) (head slot : Nat) (s : Part) (pages : List Nat),
    b=true ∧ ys=fields u root last head slot ∧ after=m ∧
    Reduced w u h t s free head pages ∧ Removed t.slots s.slots (index last t.slots) slot

theorem shift (d : Prepare.Descent w u a h r s (pos last r) j f head pages)
    (live : 0 < (s.child j).slots.length) :
    s.start j + index last (s.child j).slots = index last r.slots := by
  cases last with
  | false => rw [d.first];simp [index]
  | true =>
    have end_ : s.stop j=r.slots.length := by rw [d.last,Row.last,d.order]
    simp only [index,↓reduceIte]
    unfold Row.stop at end_
    omega

theorem ascend (d : Prepare.Descent w u a h r s (pos last r) j f head pages)
    (b : Block w a (h+1) r) (nd : (r.part a).pages.Nodup)
    (sub : post root last u (s.child j) (h+1) head m ok ys after) :
    post root last w (r.part a) (h+2) f m ok ys after := by
  obtain ⟨v,free,slot,t,extra,rfl,rfl,rfl,child,hit⟩ := sub
  obtain ⟨z,root_,_,removed⟩ := d.ascend b nd child
  have gone := removed _ _ hit
  rw [shift d (by have := hit.size;omega)] at gone
  exact ⟨v,free,slot,z,extra++pages,rfl,rfl,rfl,root_,gone⟩

end ViveProofs.Libraries.BTree.Pages.Extreme
