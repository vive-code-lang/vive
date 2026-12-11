-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ResidentEdit.Model
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Cursor

/-! The wrapper's symbolic slots distinguish the values supplied
    before the callback and the fields of its arbitrary answer. -/
namespace Vive.Compiler.Correspondence.ResidentEdit
open Core Reference Library
open Framed.Indexed.Edits.Workers (taken kept)

inductive Word where
  | index
  | first
  | size
  | absolute
  deriving DecidableEq

inductive Atom where
  | owner
  | old
  | loan
  | opened
  | taken
  | vacant
  | item
  | kept
  | updated
  | front | last | parked | restored | tail
  deriving DecidableEq

abbrev Cell := Adapter.Symbol Word Atom
abbrev Number := Adapter.Number Word
abbrev Frame := Adapter.Template Word Atom

def Input.number (x : Input) : Word → UInt64
  | .index => x.index
  | .first => x.owner.first
  | .size => x.owner.count
  | .absolute => x.owner.first+x.index

def Input.old (x : Input) := x.read.getD (.word 0)
def Input.pos (x : Input) := x.owner.at_ x.index
def Input.cells (x : Input) := x.owner.table.2
def Input.cap (x : Input) := x.owner.table.1
def Input.vacant (x : Input) := match x.owner with
  | .sparse n vs => Value.indexed (n-1) (vs.setIfInBounds x.index.toNat none)
  | .cell _ => .buffer 1 #[]
  | _ => x.owner.value

def Input.array (x : Input) : List Value := match x.owner with | .array xs => xs | _ => []
def Input.front (x : Input) := x.array.dropLast
def Input.last (x : Input) := x.array.getLast?.getD (.word 0)

def object (x : Input) (y : Answer) : Atom → Value
  | .owner => x.owner.value
  | .old => x.old
  | .loan => .reference x.old
  | .opened => .compact x.cap (.startAt x.cells x.pos)
  | .taken => .compact x.cap (taken x.cells x.pos)
  | .vacant => x.vacant
  | .item => y.item
  | .kept => .compact x.cap (kept x.cells x.pos y.item)
  | .updated => y.owner x
  | .front => .record x.front
  | .last => x.last
  | .parked => .record (x.front.set x.index.toNat x.last)
  | .restored => .record (x.front.set x.index.toNat y.item)
  | .tail => if x.index.toNat < x.front.length then x.last else y.item

def memory (x : Input) (y : Answer) : Nat → Memory
  | 0 => x.mem
  | 1 => y.mem
  | 2 => x.owner.write x.index y.item y.mem
  | _ => y.final x

structure Case where
  kind : Kind
  n : Nat
  present : Bool

structure Given (b : Case) where
  x : Input
  y : Answer
  kind : x.owner.kind = b.kind
  valid : x.owner.Well
  hit : x.read.isSome = b.present

theorem Given.old (u : Given b) : u.x.read = if b.present then some u.x.old else none := by
  rw [←u.hit]
  cases h : u.x.read <;> simp [h,Input.old]

theorem Given.active (u : Given b) (ok : b.present = true) : u.x.read = some u.x.old := by
  rw [u.old,ok]; rfl

def Given.field (u : Given b) (k : Nat) := if k < b.n then u.x.state k else u.y.state (k-b.n)

def Given.env (u : Given b) : Adapter.Env Word Atom where
  object := object u.x u.y
  scalar := u.x.number
  saved := ((List.range (b.n+b.n)).map u.field).toArray
  memory := memory u.x u.y
  policy := u.x.policy

abbrev world (b : Case) : Adapter.World (Given b) Word Atom := Given.env

def Kind.header (k : Kind) (backing : Atom) : List Cell := match k with
  | .child => [.object backing,.word (.ref .first),.word (.ref .size),.word (.ref .index)]
  | _ => [.object backing,.word (.ref .index)]

def Kind.updated : Kind → Atom | .view _ => .owner | _ => .updated
def Kind.final : Kind → Nat | .view _ => 3 | _ => 1
def Kind.position : Kind → Word | .child => .absolute | _ => .index

def public_ (head : List Cell) (n offset : Nat) : Frame := (head ++ (List.range n).map fun i => (.saved (offset+i) : Cell)).toArray

def Case.args (b : Case) := public_ (b.kind.header .owner) b.n 0
def Case.invoke (b : Case) := public_ [.object .old] b.n 0
def Case.answer (b : Case) := public_ [.object .item] b.n b.n
def Case.result (b : Case) := public_ (b.kind.header b.kind.updated) b.n b.n

end Vive.Compiler.Correspondence.ResidentEdit
