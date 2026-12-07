-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Guarded
import Vive.Core.Reference.Library.Adapter.Structure
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Cursor

/-! Symbolic operands for a case of an indexed edit. Each value
    denotes an earlier place, its proposed replacement, or the
    resulting holder after replacing the remaining path. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
open Core Reference Library
open Adapter (Payload)

structure Input where
  storage : Reference.Value
  item : Reference.Value
  numbers : Numbers
  policy : RunPolicy
  mem : Memory
  slots : Slots := #[]

inductive Atom where
  | initial (steps : Path)
  | revised (steps remaining : Path)
  | item
  | vacant (base : Path) (pos : Arg)
  | opened (base : Path) (at_ : Arg)
  | taken (base : Path) (at_ : Arg)
  | kept (base : Path) (at_ : Arg) (after : Atom)
  deriving DecidableEq

inductive Scalar where
  | pos (i : Nat)
  | len (base : Path)
  deriving DecidableEq

abbrev Operand := Payload Scalar Atom
abbrev Frame := Adapter.Structured Scalar Atom
abbrev Address := Adapter.Number Scalar

def Input.read (x : Input) (steps : Path) := select x.storage (ords x.numbers steps)
def Input.holder (x : Input) (base : Path) := (x.read base).getD (.word 0)
def Input.cells (x : Input) (base : Path) := (buffer (x.holder base)).2
def Input.cap (x : Input) (base : Path) := (buffer (x.holder base)).1
def Input.first (x : Input) (k : Arg) := (x.numbers.value k).toNat

def Input.scalar (x : Input) : Scalar → UInt64
  | .pos i => x.numbers i
  | .len base => (x.cells base).size.toUInt64

def vacate (v : Reference.Value) (i : Nat) : Reference.Value :=
  match v with
  | .indexed n cells => .indexed (n-1) (cells.setIfInBounds i none)
  | .buffer cap _ => .buffer cap #[]
  | _ => v

def Input.get (x : Input) : Atom → Reference.Value
  | .initial path => x.holder path
  | .revised path suffix =>
    (((x.read path).bind (replace · x.item (ords x.numbers suffix))).map Prod.fst).getD (.word 0)
  | .item => x.item
  | .vacant base pos => vacate (x.holder base) (x.first pos)
  | .opened base k => .compact (x.cap base) (.startAt (x.cells base) (x.first k))
  | .taken base k => .compact (x.cap base) (taken (x.cells base) (x.first k))
  | .kept base k a => .compact (x.cap base) (kept (x.cells base) (x.first k) ((cell? (x.get a) (x.first k)).getD (.word 0)))

def Input.env (x : Input) : Adapter.Env Scalar Atom := {
  scalar := x.scalar, object := x.get, policy := x.policy, memory := fun _ => x.mem, saved := x.slots }

def initial (steps : Path) : Operand := .atom (.initial steps)
def incoming : Operand := .atom .item
def revised (steps tail_ : Path) : Operand := .atom (.revised steps tail_)

def address : Arg → Address | .reg k => .ref (.pos k) | .lit k => .lit k
theorem Input.position (x : Input) (a : Arg) : x.env.number (address a) = x.numbers.value a := by cases a <;> rfl

variable {x : Input} {path rest : Path} {old item : Reference.Value}

theorem prior (read : x.read path = some old) : (initial path).value x.env = old := by
  simp [initial,Payload.value,Input.env,Input.get,Input.holder,read]

theorem changed (read : x.read path = some old) (done : replace old x.item (ords x.numbers rest) = some (value,removed)) :
    (revised path rest).value x.env = value := by
  simp [revised,Payload.value,Input.env,Input.get,read,done]

private theorem select_append (root : Reference.Value) (xs ys : List Nat) :
    select root (xs++ys) = (select root xs).bind (select · ys) := by
  induction xs generalizing root with
  | nil => rfl
  | cons i rest ih => simp [select,ih,Option.bind_assoc]

theorem descend (read : x.read path = some old) (step : cell? old (h.position x.numbers) = some item) :
    x.read (path ++ [h]) = some item := by
  unfold Input.read ords at *
  rw [List.map_append,select_append,read]
  simp [select,step]

def parts (path : Path) (n : Nat) := (List.range n).map fun j => initial (path++[.field n j])

def product (path : Path) (n j : Nat) (slot : Operand) : Operand := Payload.tuple ((parts path n).set j slot)

private theorem parts_value (here : x.read path = some (.record vs)) :
    (parts path vs.length).map (Payload.value x.env) = vs := by
  apply List.ext_getElem
  · simp [parts]
  intro i bound h
  simp only [parts,List.getElem_map,List.getElem_range]
  exact prior (descend here (List.getElem?_eq_getElem h))

theorem product_value (here : x.read path = some (.record vs)) (v : Operand) (i : Nat) :
    (product path vs.length i v).value x.env = .record (vs.set i (v.value x.env)) := by
  rw [product,Payload.value_tuple,List.map_set,parts_value here]

theorem unchanged (get : cell? old i = some item) : set old i item = old := by
  cases old <;> try contradiction
  case record xs =>
    obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp get
    simp [set]
  case buffer cap xs =>
    obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp get
    simp [set,Array.setIfInBounds,bound]
  case indexed n cells =>
    obtain ⟨bound,same⟩ := Array.getElem?_eq_some_iff.mp (occupiedCells.full get)
    simp [set,Array.setIfInBounds,bound,←same]

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers

