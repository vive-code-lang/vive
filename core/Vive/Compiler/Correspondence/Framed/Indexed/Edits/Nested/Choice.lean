-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested.Inputs
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Wrapped

/-! Partition executions by the first missing subscript. Buffer
    adapters first evaluate an additional outer length guard. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
open Core Reference Library FrameOccupancy.Composition
open Workers (Case Wrapped Input Path Operand branches)

def Plan.permits (a : Plan) (x : Input) := !a.buffered || x.within a.key

theorem Plan.holder {a : Plan} {x : Input} (h : Shaped rs (layout rs a.ty) x.storage) (buf : a.buffered = true) : x.isBuffer := by
  unfold buffered at buf
  split at buf
  · rename_i ty eq
    rw [eq] at h
    exact Input.buffer_of_shape h
  · contradiction

inductive Trial where
  | inline (b : Case)
  | outer (b : Wrapped)

namespace Trial

def path : Trial → Case | .inline b => b | .outer b => b.toCase
def allowed : Trial → Bool | .inline _ => true | .outer b => b.below
def ok (t : Trial) := t.allowed && t.path.spec.ok
def next (t : Trial) := if t.allowed then t.path.spec.after else t.path.spec.before
def old (t : Trial) := if t.allowed then t.path.spec.displaced else Workers.incoming

def Given : Trial → Type | .inline b => b.Given | .outer b => b.Given
def input : (t : Trial) → t.Given → Input | .inline _,x => x.val | .outer _,x => x.val.val
abbrev world (t : Trial) := Adapter.World.structured (fun x => (t.input x).env)

def reader (p : Checked) : (t : Trial) → Adapter.Reader t.world p
  | .inline b => b.reader p
  | .outer b => b.reader p

theorem described (t : Trial) (x : t.Given) : Workers.Describes (t.input x) (t.input x).storage t.path.keys t.path.spec := by
  cases t
  · exact Case.described x
  · exact Case.described x.val

def localCase (a : Plan) (i : Option Nat) : Trial := .inline ⟨a.path,i⟩
def bufCase (a : Plan) (below : Bool) (i : Option Nat) : Trial := .outer ⟨⟨a.path,i⟩,a.key,below⟩

def choices (a : Plan) : List Trial :=
  if a.buffered then (branches a.path).map (bufCase a false) ++ (branches a.tail).map (bufCase a true)
  else (branches a.path).map (localCase a)

end Trial

structure Chosen (t : Trial) (a : Plan) (x : Input) (y : t.Given) : Prop where
  input : t.input y = x
  path : t.path.keys = a.path
  allowed : t.allowed = a.permits x

theorem Plan.choose (a : Plan) {x : Input} (place : Workers.Shape rs a.ty a.path a.leaf)
    (typed : Shaped rs (layout rs a.ty) x.storage) :
    ∃ t ∈ Trial.choices a, ∃ y : t.Given, Chosen t a x y := by
  obtain ⟨miss,case_⟩ := place.classify (u:=x.numbers) typed
  cases buf : a.buffered
  · refine ⟨.localCase a miss,?_,⟨x,case_⟩,rfl,rfl,?_⟩
    · simpa [Trial.choices,buf] using List.mem_map_of_mem (f:=Trial.localCase a) case_.branch
    · simp [Trial.allowed,Trial.localCase,Plan.permits,buf]
  · have buffer := a.holder typed buf
    cases ok : x.within a.key
    · refine ⟨.bufCase a false miss,?_,⟨⟨x,case_⟩,buffer,ok⟩,rfl,rfl,?_⟩
      · simp only [Trial.choices,buf,↓reduceIte,List.mem_append]
        exact .inl (List.mem_map_of_mem case_.branch)
      · simp [Trial.allowed,Trial.bufCase,Plan.permits,buf,ok]
    · refine ⟨.bufCase a true miss,?_,⟨⟨x,case_⟩,buffer,ok⟩,rfl,rfl,?_⟩
      · simp only [Trial.choices,buf,↓reduceIte,List.mem_append]
        exact .inr (List.mem_map_of_mem (Workers.remainder case_ buffer ok))
      · simp [Trial.allowed,Trial.bufCase,Plan.permits,buf,ok]

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
