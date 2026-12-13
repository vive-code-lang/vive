-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeKeys.Model
import ViveProofs.Libraries.Slices.Bounds.Worker
import ViveProofs.Libraries.Slices.Parameter

namespace ViveProofs.Libraries.Authored.DequeKeys.Bounds
open Vive.Core Reference Library IndexedSort
open Slices.Bounds (Side)

def code (compare : String) : List Instr :=
  [.step (.borrow 4 0 ⟨true,[0]⟩) 1 1,
   .step (.slen 13 4) 2 2,
   .step (.scap 11 4) 3 3,
   .step (.scalar 16 (.project 0 ⟨true,[1]⟩)) 4 4,
   .step (.bin .sub 12 (.reg 11) (.reg 16)) 5 5,
   .step (.select .lt 12 (.reg 13) (.reg 12) (.reg 13) (.reg 12)) 6 6,
   .step (.cmp .eq (.reg 12) (.reg 13)) 17 7,
   .step (.set 15 (.lit 0)) 8 8,
   .step (.borrowCell 6 4 (.reg 15)) 9 43,
   .step (.set 5 (.lit 1)) 10 10,
   .step (.call compare [] [6,1,5] []) 11 11,
   .step (.drop 6) 12 12,
   .step (.cmp .lt (.reg 5) (.reg 2)) 13 17,
   .step (.set 10 (.lit 0)) 14 14,
   .step (.set 14 (.reg 12)) 15 15,
   .step (.bin .sub 7 (.reg 13) (.reg 12)) 16 16,
   .jump 20,
   .step (.set 10 (.reg 16)) 18 18,
   .step (.set 14 (.lit 0)) 19 19,
   .step (.set 7 (.reg 12)) 20 20,
   .step (.set 3 (.reg 10)) 21 21,
   .step (.cmp .eq (.reg 7) (.lit 0)) 44 22,
   .step (.cmp .lt (.lit 1) (.reg 7)) 23 32,
   .step (.bin .shr 8 (.reg 7) (.lit 1)) 24 24,
   .step (.bin .add 9 (.reg 3) (.reg 8)) 25 25,
   .step (.borrowCell 6 4 (.reg 9)) 26 45,
   .step (.set 5 (.lit 1)) 27 27,
   .step (.call compare [] [6,1,5] []) 28 28,
   .step (.drop 6) 29 29,
   .step (.select .lt 3 (.reg 5) (.reg 2) (.reg 9) (.reg 3)) 30 30,
   .step (.bin .sub 7 (.reg 7) (.reg 8)) 31 31,
   .jump 22,
   .step (.borrowCell 6 4 (.reg 3)) 33 46,
   .step (.set 5 (.lit 1)) 34 34,
   .step (.call compare [] [6,1,5] []) 35 35,
   .step (.drop 6) 47 47,
   .step (.bin .add 9 (.reg 3) (.lit 1)) 37 37,
   .step (.select .lt 3 (.reg 5) (.reg 2) (.reg 9) (.reg 3)) 38 38,
   .step (.bin .sub 17 (.reg 3) (.reg 10)) 39 39,
   .step (.bin .add 3 (.reg 17) (.reg 14)) 40 40,
   .ret true,
   .step (.drop 3) 42 42,
   .ret false,
   .step (.endLoans [4]) 42 42,
   .step (.endLoans [4]) 38 38,
   .step (.endLoans [4]) 41 41,
   .step (.endLoans [4]) 41 41,
   .step (.endLoans [4]) 36 36]

abbrev Worker := Slices.Keyed .order code 14
def inspect := Slices.Keyed.inspect .order code 14 10
def args (r : Query k) (side : Side) (out : Option Value) :=
  Slices.Parameter.params (ref r.ring.value) (ref r.needle) side.limit out
def test (r : Query k) (side : Side) (i : Nat) := Slices.Bounds.earlier side k.order (r.ring.at_ i) r.needle
abbrev Answer (r : Query k) (side : Side) := Slices.Bounds.Boundary (test r side) r.ring.len
abbrev Cursor (r : Query k) (side : Side) := Slices.Bounds.Cursor (test r side) r.ring.len

theorem Answer.partition {r : Query k} (answer : Answer r side pos) (ordered : Sorted k.order r.ring.at_ r.ring.len)
    (i : Nat) (lo : i < r.ring.len) : i < pos ↔ test r side i :=
  answer.exact_ (Slices.Bounds.initial side ordered r.needle) i lo

def post (r : Query k) (side : Side) : Post := fun ok out m =>
  ∃ i, ok = true ∧ out = args r side (reg i) ∧ m = r.mem ∧ Answer r side i

def position (r : Query k) (side : Side) (w : Run r.ring) (i : Nat) (s : Bank) : Bank
  | 0 => ref r.ring.value | 1 => ref r.needle | 2 => word side.limit
  | 3 => reg (w.base+i) | 10 => reg w.base | 14 => reg w.offset | j => s j

def state (r : Query k) (side : Side) (w : Run r.ring) (i n : Nat) (s : Bank) :=
  (((position r side w i s).set 4 (ref r.ring.storage)).set 6 none).set 7 (reg n)

end ViveProofs.Libraries.Authored.DequeKeys.Bounds
