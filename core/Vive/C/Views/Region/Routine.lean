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

/-- Once the reduction and its entry dispatch match, a conflicting
    shape refuses the definition. Otherwise try the row helpers. -/
def Routine.read : Reader Routine.valid := fun s ps =>
  match Parser.reduction s ps with
  | some k => k.accept.map fun x => ⟨.reduce x.val,x.property⟩
  | none =>
    match Matrix.rows s ps with
    | some x => some ⟨.rows x.val none,x.property⟩
    | none => (Ordered.rows s ps).map fun (x,f) => ⟨.rows x.val (some f),x.property⟩

abbrev Routed := Named Routine.read
abbrev Routed.routine (e : Routed u s) := e.kernel
def route (u : TranslationUnit) (sym : String) : Option (Routed u sym) := named Routine.read u sym

end Vive.C.Views.Region
