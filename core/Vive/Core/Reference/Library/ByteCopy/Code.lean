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
    .step (.init 1 (.reg 0)) 2 12,
    .step (.set 3 (.reg 0)) 3 3,.step (.set 5 (.lit 0)) 4 4,
    .step (.cmp .lt (.reg 5) (.reg 0)) 5 10,
    .step (.set 4 (.reg 5)) 6 6,
    .step (.scalar 2 (.octetOfWord (.lit 0))) 7 11,
    .step (.put 1 2) 8 11,.step (.bin .add 5 (.reg 5) (.lit 1)) 9 9,
    .jump 4,.ret true,
    .step (.drop 1) 12 12,.ret false]
  | .buffer => [
    .step (.len 3 0) 1 1,
    .step (.init 1 (.reg 3)) 2 12,
    .step (.len 4 0) 3 3,.step (.set 6 (.lit 0)) 4 4,
    .step (.cmp .lt (.reg 6) (.reg 4)) 5 10,
    .step (.byteLoad 5 0 (.reg 6) .u8) 6 11,
    .step (.scalar 2 (.octetOfWord (.reg 5))) 7 11,
    .step (.put 1 2) 8 11,.step (.bin .add 6 (.reg 6) (.lit 1)) 9 9,
    .jump 4,.ret true,
    .step (.drop 1) 12 12,.ret false]
  | .vector => [
    .step (.len 2 0) 1 1,
    .step (.call name [] [2,3] []) 2 14,
    .step (.init 4 (.reg 3)) 3 14,
    .step (.len 5 0) 4 4,.step (.set 7 (.lit 0)) 5 5,
    .step (.cmp .lt (.reg 7) (.reg 5)) 6 11,
    .step (.byteLoad 6 0 (.reg 7) .u8) 7 13,
    .step (.scalar 8 (.octetOfWord (.reg 6))) 8 13,
    .step (.put 4 8) 9 13,.step (.bin .add 7 (.reg 7) (.lit 1)) 10 10,
    .jump 5,.step (.pack 1 [4,2]) 12 12,.ret true,
    .step (.drop 4) 14 14,.ret false]
def Mode.slots (k : Mode) := if k=.vector then 7 else 5
abbrev Shape (q : CheckedProc) (k : Mode) (name : String := "") := Body q (code name k) k.slots
def Mode.enter (k : Mode) := if k=.vector then 5 else 4
def Mode.end_ (k : Mode) := k.enter + 6
def Mode.work (k : Mode) (r : Request) (i filled : Nat) (last cell : Option Value) : Slots :=
  let b := some (k.prefix_ r filled)
  let n := word r.count
  let j := word i.toUInt64
  match k with
  | .zero => #[n,b,cell,n,last,j,n]
  | .buffer => #[Bytes.view r.view,b,cell,n,n,last,j]
  | .vector => #[Bytes.view r.view,none,n,word (k.capacity r).toUInt64,b,n,last,j,cell]
def Mode.header (k : Mode) (r : Request) (i : Nat) (last : Option Value) := k.work r i i last none
def Mode.loaded (k : Mode) (r : Request) (i : Nat) := if k=.zero then word i.toUInt64 else word (k.bytes r i).toUInt64
def mem (k : Mode) (r : Request) := (k.result r).2
def started (k : Mode) (r : Request) (q : CheckedProc) (i : Nat) (last : Option Value) := (⟨q,k.enter,k.header r i last⟩ : Machine.Frame)
def cycle (k : Mode) (r : Request) (q : CheckedProc) (i : Nat) (last : Option Value) (p : Checked) (n : Nat) :=
  Machine.exec p r.policy (n+6) (started k r q i last) [] (mem k r)=
    Machine.exec p r.policy n (started k r q (i+1) (k.loaded r i)) [] (mem k r)

end Vive.Core.Reference.Library.ByteCopy
