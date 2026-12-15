-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Chain

namespace ViveProofs.Libraries.BTree.Pages

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

/-- A finished root is a leaf or holds at least one separator. -/
structure Root (w : Indices) (t : Part) (h : Nat) : Prop where
  live : Live w (h+1) t
  branch : h ≠ 0 → 0 < w.map t.addr
  distinct : t.pages.Nodup

namespace Shrink

def code : List Instr :=
  [.step (.load 3 0 (.reg 1)) 1 9,
   .step (.cmp .eq (.reg 3) (.lit 0)) 2 8,
   .step (.bin .add 5 (.reg 1) (.lit 10)) 3 3,
   .step (.load 4 0 (.reg 5)) 4 9,
   .step (.cmp .eq (.reg 4) (.lit 0)) 8 5,
   .step (.store 0 (.reg 1) (.reg 2)) 6 9,
   .step (.set 2 (.reg 1)) 7 7,
   .step (.set 1 (.reg 4)) 8 8,
   .ret true,
   .ret false]

abbrev Layout (q : CheckedProc) := PLift (Body q code 3)
def inspect (q : CheckedProc) := body? q code 3

def args (w : Indices) (root free : Nat) := #[w.slot,reg root,reg free]

structure Reset (w u : Indices) (old now : Part) (h d free head : Nat) (pages : List Nat) : Prop where
  tree : Root u now d
  depth : d=h ∨ d+1=h
  order : now.slots=old.slots
  custody : Recycled w u old.pages now.pages pages free head

def post (w : Indices) (t : Part) (h free : Nat) (m : Memory) : Post := fun b ys after =>
  ∃ (u : Indices) (x : Part) (d head : Nat) (pages : List Nat),
    b=true ∧ ys=args u x.addr head ∧ after=m ∧ Reset w u t x h d free head pages

theorem stable (tree : Root w t h) : post w t h free m true (args w t.addr free) m :=
  ⟨w,t,h,free,[],rfl,rfl,rfl,tree,.inl rfl,rfl,.refl⟩

theorem dropRoot (b : Block w a (d+1) (.one x)) (nd : (a::x.pages).Nodup) (fit : free < UInt64.size) :
    Reset w (w.write a free) ((Row.one x).part a) x (d+1) d free a [a] := by
  have edit : Changed w (w.write a free) [a] := .write b.hdr.toExtent (by simp) (by omega) (by omega)
  have ok := List.nodup_cons.mp nd
  have old := b.kids 0 (by omega)
  have child : Ready (w.write a free) (d+1) x :=
    old.moved edit (fun i mem bad => by
      have eq : i=a := by simpa using bad
      exact ok.1 (eq ▸ mem))
  have root : Root (w.write a free) x d := ⟨child.1,fun _ => by have := child.2 (by omega);omega,ok.2⟩
  have low := b.hdr.size
  have added : Chain (w.write a free) free [a] a :=
    .cons (b.hdr.toExtent.moved edit.toSame) (w.at_write (by omega) fit) .nil
  exact ⟨root,.inr rfl,rfl,edit.enlarge (by simp [Row.part]),.refl _,added⟩

end Shrink

end ViveProofs.Libraries.BTree.Pages
