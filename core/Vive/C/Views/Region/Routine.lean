-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Entry
import Vive.C.Views.Region.Ordered.Parser

/-!
An arithmetic prologue enters its fast helper when the shape guard succeeds. Each accepted worker retains its exact original text, shape and ordinary body. The helper may publish a word and write bytes before returning.
-/

namespace Vive.C.Views.Region

inductive Routine where
  | reduce (body : Kernel)
  | rows (body : Matrix.Kernel) (after : Option Ordered.Final)

def Routine.output : Routine → Nat
  | .reduce k => k.data.output
  | .rows .. => 4

def Routine.valid : Routine → Prop
  | .reduce k => k.Agrees
  | .rows k _ => Matrix.valid k

def Routine.admits (r : Routine) (a : Args) :=
  match r with
  | .reduce k => k.shape.admits a
  | .rows k f => Ordered.accepts k f a

structure Completion where
  word : UInt64
  heap : Heap

def Routine.exec (r : Routine) (h : ByteIO.Host) (a : Args) (env : IEEE.Ambient.Formula.Host σ)
    (st : σ) (out : Completion) (last : σ) :=
  match r with
  | .reduce k => k.data.publishes h a env st out.word last ∧ out.heap = a.heap
  | .rows k f => Ordered.perform k f h env a st out.heap last ∧ out.word = a.values 2

inductive Candidate (text : String) where
  | reduce (b : Binding text) (ok : b.kernel.Agrees)
  | rows (b : Matrix.Binding text)
  | ordered (b : Ordered.Binding text)

def Candidate.routine : Candidate text → Routine
  | .reduce b _ => .reduce b.kernel
  | .rows b => .rows b.kernel none
  | .ordered b => .rows b.kernel (some b.final)

theorem Candidate.valid (c : Candidate text) : c.routine.valid := by
  cases c with
  | reduce _ ok => exact ok
  | rows b | ordered b => exact b.shape

def Candidate.symbol : Candidate text → String
  | .reduce b _ => b.symbol
  | .rows b => b.symbol
  | .ordered b => b.symbol

def Candidate.params : Candidate text → Vars
  | .reduce b _ => b.params
  | .rows _ | .ordered _ => Matrix.Reader.parameters

def Candidate.ordinary : Candidate text → String
  | .reduce b _ => b.sections.ordinary
  | .rows b => b.pieces.ordinary
  | .ordered b => b.pieces.ordinary

def recognize (text : String) : Option (Candidate text) :=
  match binding text with
  | some b => if ok : b.kernel.Agrees then some (.reduce b ok) else none
  | none => (Matrix.identify text).map .rows <|> (Ordered.identify text).map .ordered

structure Routed (unit : TranslationUnit) (sym : String) where
  text : String
  included : text ∈ unit.definitions
  binding : Candidate text
  named : binding.symbol = sym

abbrev Routed.routine (e : Routed u s) := e.binding.routine

def route (u : TranslationUnit) (sym : String) : Option (Routed u sym) :=
  u.definitions.attach.findSome? fun ⟨text,member⟩ => do
    let b ← recognize text
    if named : b.symbol = sym then return ⟨text,member,b,named⟩
    none

end Vive.C.Views.Region
