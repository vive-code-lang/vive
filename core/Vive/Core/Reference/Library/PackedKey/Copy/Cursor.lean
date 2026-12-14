-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Copy.Block
import Vive.Core.Reference.Library.PackedKey.Span.Read
import Vive.Core.Reference.Library.PackedKey.Blend.Read
import Vive.Core.Reference.Library.Adapter.Flow.Reader
import Vive.Core.Reference.Library.Adapter.Structure

namespace Vive.Core.Reference.Library.PackedKey.Copy
open Adapter

def Input.shifted (x : Input) := x.amount≠0 ∧ 0<x.groups
instance (x : Input) : Decidable x.shifted := inferInstanceAs (Decidable (_≠_ ∧ _<_))
inductive Stage where
  | enter | plan | setup | each | finish
  deriving DecidableEq
def Stage.mark : Stage → UInt64 | .enter=>0 | .plan=>1 | .setup=>2 | .each=>3 | .finish=>4

structure Cursor where
  x : Input
  stage : Stage
  j : Nat
  saved : Slots
  bound : j≤x.groups
  valid : stage≠.enter → x.valid
  early : stage≠.each → stage≠.finish → j=0
  last : stage=.finish → j=x.groups

def first (x : Input) : Cursor :=
  ⟨x,.enter,0,#[],Nat.zero_le _,by simp,by simp,by simp⟩
def begin_ (x : Input) (s : Slots) (go : x.valid) (k : Stage) (h : k≠.finish) : Cursor :=
  ⟨x,k,0,s,Nat.zero_le _,fun _=>go,by simp,fun b=>(h b).elim⟩
def next (x : Input) (s : Slots) (go : x.valid) (n : Nat) (le : n≤x.groups) : Cursor :=
  ⟨x,.each,n,s,le,fun _=>go,by simp,by simp⟩
def end_ (x : Input) (s : Slots) (go : x.valid) : Cursor :=
  ⟨x,.finish,x.groups,s,Nat.le_refl _,fun _=>go,by simp,by simp⟩

inductive Mark where
  | stage | shift_ | src | dst | index | start | count | limit | head | read | groups | tail
  | source | target | amount | pos | left | right | leading | trailing
  deriving DecidableEq
inductive Store where | source | dest | front | here | after | result deriving DecidableEq
abbrev F := Formula Mark
abbrev Part := Payload F Store
abbrev Slot := Symbol F Part
def var (a : Mark) : F := .var a

def Cursor.store (c : Cursor) : Store → Key
  | .source=>c.x.src | .dest=>c.x.dest | .front=>c.x.front
  | .here=>c.x.copy c.j | .after=>c.x.copy (c.j+1) | .result=>c.x.finish

def source (c : Cursor) : Env Mark Store where
  scalar
    | .stage=>c.stage.mark | .shift_=>if c.x.shifted then 1 else 0
    | .src=>c.x.src.size | .dst=>c.x.dest.size | .index=>c.x.index | .start=>c.x.start | .count=>c.x.count
    | .limit=>c.x.srcEnd.toUInt64 | .head=>c.x.head.toUInt64 | .read=>c.x.read.toUInt64
    | .groups=>c.x.groups.toUInt64 | .tail=>c.x.tail.toUInt64
    | .source=>(c.x.cell 0).toUInt64 | .target=>(c.x.slot 0).toUInt64
    | .amount=>(Endian.bits c.x.amount).toUInt64
    | .pos=>c.j.toUInt64 | .left=>c.x.left c.j | .right=>c.x.left (c.j+1)
    | .leading=>c.x.leading | .trailing=>c.x.trailing
  object k := (c.store k).data.owner
  memory _ := c.x.mem
  policy := c.x.policy
  saved := c.saved

def symbols (c : Cursor) := Formula.adapt (source c)
def env (c : Cursor) : Env Mark Part := {source c with object:=(symbols c).structured.object}
abbrev values (c : Cursor) := Formula.adapt (env c)
def eval (c : Cursor) (f : F) := f.eval (source c).scalar

def at_ := var .index
def start := var .start
def n := var .count
def limit := start+n
def offset := at_ &&& 7
def room := (8-offset) &&& 7
def head (short : Bool) := if short then n else room
def read := start+var .head
def remain := n-var .head
def residue := remain &&& 7
def complete := remain >>> 3
def groups (pad : Bool) := if pad then complete+1 else complete
def tail (pad : Bool) := if pad then (0:F) else residue
def readSlot := var .read >>> 3
def putSlot := (at_+var .head) >>> 3
def amount := Formula.binary .mul (var .read &&& 7) 8
def j := var .pos
def input := var .source+j
def output := var .target+j
def merged := (var .left <<< var .amount) ||| (var .right >>> (64-var .amount))
end Vive.Core.Reference.Library.PackedKey.Copy
