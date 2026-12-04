-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCopy.Model
import Vive.Core.Reference.Library.Body

/-! The allocated frames of the two copy loops and linear zero
    initialization. A source byte is loaded before insertion
    and the resident count increases once per iteration. -/
namespace Vive.Core.Reference.Library.ByteCopy

def code (name : String) : Mode → List Instr
  | .zero => [
    .step (.set 6 (.reg 0)) 1 1,
    .step (.init 1 (.reg 0)) 2 4,
    .jump 5,.step (.drop 1) 4 4,.ret false,
    .step (.set 3 (.reg 0)) 6 6,.step (.set 5 (.lit 0)) 7 7,
    .step (.cmp .lt (.reg 5) (.reg 0)) 8 13,
    .step (.set 4 (.reg 5)) 9 9,
    .step (.scalar 2 (.octetOfWord (.lit 0))) 10 3,
    .step (.put 1 2) 11 3,.step (.bin .add 5 (.reg 5) (.lit 1)) 12 12,
    .jump 7,.ret true]
  | .buffer => [
    .step (.len 3 0) 1 1,
    .step (.init 1 (.reg 3)) 2 4,
    .jump 5,.step (.drop 1) 4 4,.ret false,
    .step (.len 4 0) 6 6,.step (.set 6 (.lit 0)) 7 7,
    .step (.cmp .lt (.reg 6) (.reg 4)) 8 13,
    .step (.byteLoad 5 0 (.reg 6) .u8) 9 3,
    .step (.scalar 2 (.octetOfWord (.reg 5))) 10 3,
    .step (.put 1 2) 11 3,.step (.bin .add 6 (.reg 6) (.lit 1)) 12 12,
    .jump 7,.ret true]
  | .vector => [
    .step (.len 5 0) 1 1,
    .step (.call name [] [5,3] []) 2 14,
    .step (.init 2 (.reg 3)) 3 14,
    .step (.set 6 (.lit 0)) 4 4,
    .step (.cmp .lt (.reg 6) (.reg 5)) 5 11,
    .step (.byteLoad 7 0 (.reg 6) .u8) 6 13,
    .step (.scalar 4 (.octetOfWord (.reg 7))) 7 13,
    .step (.put 2 4) 8 13,
    .step (.drop 7) 9 9,
    .step (.bin .add 6 (.reg 6) (.lit 1)) 10 10,
    .jump 4,.step (.pack 1 [2,5]) 12 12,.ret true,
    .step (.drop 2) 14 14,.ret false]
def Mode.slots (k : Mode) := if k=.vector then 6 else 5
abbrev Shape (q : CheckedProc) (k : Mode) (name : String := "") := Body q (code name k) k.slots
def Mode.enter (k : Mode) := if k=.vector then 4 else 7
def Mode.end_ (k : Mode) := if k=.vector then 11 else 13
def Mode.price (k : Mode) := if k=.vector then 7 else 6
def Mode.work (k : Mode) (r : Request) (i filled : Nat) (last cell : Option Value) : Slots :=
  let b := some (k.prefix_ r filled)
  let n := word r.count
  let j := word i.toUInt64
  match k with
  | .zero => #[n,b,cell,n,last,j,n]
  | .buffer => #[Bytes.view r.view,b,cell,n,n,last,j]
  | .vector => #[Bytes.view r.view,none,b,word (k.capacity r).toUInt64,cell,n,j,last]
def Mode.header (k : Mode) (r : Request) (i : Nat) (last : Option Value) := k.work r i i last none
def Mode.loaded (k : Mode) (r : Request) (i : Nat) := if k=.zero then word i.toUInt64 else word (k.bytes r i).toUInt64
def Mode.last (k : Mode) (r : Request) (i : Nat) := if k=.vector then none else k.loaded r i
def mem (k : Mode) (r : Request) := (k.result r).2
def started (k : Mode) (r : Request) (q : CheckedProc) (i : Nat) (last : Option Value) := (⟨q,k.enter,k.header r i last⟩ : Machine.Frame)
def cycle (k : Mode) (r : Request) (q : CheckedProc) (i : Nat) (last : Option Value) (p : Checked) (n : Nat) :=
  Machine.exec p r.policy (n+k.price) (started k r q i last) [] (mem k r)=
    Machine.exec p r.policy n (started k r q (i+1) (k.last r i)) [] (mem k r)

end Vive.Core.Reference.Library.ByteCopy
