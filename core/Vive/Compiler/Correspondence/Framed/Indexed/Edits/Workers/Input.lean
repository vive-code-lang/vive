-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Route
import Vive.Core.Reference.Library.Adapter.Structure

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
  deriving DecidableEq

abbrev Operand := Payload Nat Atom
abbrev Frame := Adapter.Structured Nat Atom
abbrev Address := Adapter.Number Nat

def Input.read (x : Input) (steps : Path) := select x.storage (ords x.numbers steps)

def Input.get (x : Input) : Atom → Reference.Value
  | .initial path => (x.read path).getD (.word 0)
  | .revised path suffix =>
    (((x.read path).bind (replace · x.item (ords x.numbers suffix))).map Prod.fst).getD (.word 0)
  | .item => x.item

def Input.env (x : Input) : Adapter.Env Nat Atom := {
  scalar := x.numbers, object := x.get, policy := x.policy, memory := fun _ => x.mem, saved := x.slots }

def initial (steps : Path) : Operand := .atom (.initial steps)
def incoming : Operand := .atom .item
def revised (steps tail_ : Path) : Operand := .atom (.revised steps tail_)

def address : Arg → Address | .reg k => .ref k | .lit k => .lit k
theorem Input.position (x : Input) (a : Arg) : x.env.number (address a) = x.numbers.value a := by cases a <;> rfl

variable {x : Input} {path rest : Path} {old item : Reference.Value}

theorem prior (read : x.read path = some old) : (initial path).value x.env = old := by
  simp [initial,Payload.value,Input.env,Input.get,read]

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

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
