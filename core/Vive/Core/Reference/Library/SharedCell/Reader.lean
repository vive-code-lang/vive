-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import Vive.Core.Reference.Library.Transfer.Law

/-! The shared-cell source clients use a one-element buffer. Interpret
    its contents symbolically so the adapter can move an arbitrary
    payload through the actual take, put and release instructions. -/
namespace Vive.Core.Reference.Library.SharedCell

open Adapter

def full (v : Value) := Value.buffer 1 #[v]
def empty := Value.buffer 1 #[]
def handle (id : UInt64) := Value.record [.word id]
def guardValue (id : UInt64) := Value.record [.word id,empty]
def dispose (mem : Memory) : Memory := {mem with held := mem.held-1}

structure Sample where
  key : UInt64
  item : Value
  policy : RunPolicy
  mem : Memory
  saved : Slots := #[]
  initial : Memory := {}

inductive Content where
  | item | empty | full
  deriving DecidableEq

def Content.value (s : Sample) : Content → Value
  | .item => s.item
  | .empty => SharedCell.empty
  | .full => SharedCell.full s.item

def parameters (s : Sample) : Env Unit Content where
  scalar := fun _ => s.key
  object := Content.value s
  policy := s.policy
  memory := fun
    | 0 => s.mem
    | 1 => dispose s.mem
    | 2 => s.initial
    | _ => (Reference.request s.policy s.initial 1).2
  saved := s.saved

abbrev world := World.structured parameters
abbrev Cell := Symbol Unit (Payload Unit Content)
abbrev Cells := Structured Unit Content

def atom (c : Content) : Cell := .object (.atom c)
def key : Cell := .word (.ref ())
def share : Cell := .object (.tuple [.word (.ref ())])
def held : Cell := .object (.tuple [.word (.ref ()),.atom .empty])

private theorem read {slots : Cells} (eq : slots[i]? = some (atom c)) (s : Sample) :
    liveAt ((world s).slots slots) i = .ok (c.value s) :=
  (world s).live eq rfl

def primitive (op : Op) (s : Cells) (m : Nat) : Option (Adapter.Effect world op s m) :=
  match op with
  | .take i j =>
    if h : s[i]? = some (atom .full) then
      some ⟨true,(s.set! i (atom .empty)).set! j (atom .item),m,fun x => by
        have held_ : liveAt ((world x).slots s) i = .ok (.buffer 1 #[x.item]) := read h x
        dsimp only
        rw [take_buffer held_,Env.put,Env.put]
        rfl⟩
    else none
  | .put i j =>
    if h : s[i]? = some (atom .empty) ∧ s[j]? = some (atom .item) then
      some ⟨true,(s.set! j .vacant).set! i (atom .full),m,fun x => by
        have held_ : liveAt ((world x).slots s) i = .ok (.buffer 1 #[]) := read h.1 x
        dsimp only
        rw [put_at held_ (read h.2 x),Env.put,Env.put]
        rfl⟩
    else none
  | .releaseEmpty i =>
    if h : s[i]? = some (atom .empty) ∧ m = 0 then
      some ⟨true,s.set! i .vacant,1,fun x => by
        have held_ : liveAt ((world x).slots s) i = .ok (.buffer 1 #[]) := read h.1 x
        simp only [runOp,held_,bind,Except.bind,pure,Except.pure,Env.put,h.2]
        rfl⟩
    else none
  | op => structured? parameters op s m

def reader (p : Checked) : Reader world p where primitive := primitive

end Vive.Core.Reference.Library.SharedCell
