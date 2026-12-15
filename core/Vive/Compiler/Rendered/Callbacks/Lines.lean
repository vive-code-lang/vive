-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Callbacks.Binding
import Vive.C.Callback.Lines.Cancel
import Vive.C.Callback.Lines.Score
import Vive.Core.Native.ViewC.Public

/-! Certify a line client from its selected source contract, emitted public C wrapper, internal client, foreign adapter, callback worker graph and supplied provider definition. The variable names, C symbols, labels, record layout and captured arithmetic are discovered from the two inputs. -/
namespace Vive.Compiler.Rendered.Callbacks

open Core
open Core.Reference.Library
open Vive.C.Callback.Lines (Linked)
namespace Lines

inductive Kind | cancel | score
  deriving Repr, DecidableEq

abbrev Plan (k : Kind) (p : Checked) (q : CheckedProc) :=
  match k with
  | .score => VisitLines.Score.Plan p.declarations p q
  | .cancel => VisitLines.Cancel.Plan p.declarations p q

def source (k : Kind) (p : Checked) (q : CheckedProc)
    (calls : Dialogue.Callees := Dialogue.callees p q) : Option (Plan k p q) :=
  match k with
  | .score => VisitLines.Score.select? p.declarations p q calls
  | .cancel => VisitLines.Cancel.select? p.declarations p q calls

def wire (k : Kind) : Plan k p q → CheckedProc × CheckedProc :=
  match k with
  | .score => fun plan => (plan.root.visit.call.callee,plan.binding.proc)
  | .cancel => fun plan => (plan.root.visit.call.callee,plan.binding.proc)

abbrev Port (k : Kind) (b : Plan k p q) (text : String) (m : Native.Module) (u : C.TranslationUnit) :=
  Linked text u VisitLines.symbol (profile m (wire k b).1.decl) (profile m (wire k b).2.decl)

def Valid (k : Kind) (plan : Plan k p q) (l : C.Callback.Lines.Port unit sym v w) (name : String) : Prop :=
  match k,plan with
  | .score,s => C.Callback.Lines.Score.Client s.config l name
  | .cancel,s => C.Callback.Lines.Cancel.Client l name s.fallback

instance : Decidable (Valid k plan l name) := by
  cases k <;> unfold Valid <;> dsimp <;> infer_instance

def inputs : Kind → List C.Views.Mode
  | .cancel => [⟨.bytes false,false⟩]
  | .score => [⟨.bytes false,false⟩,⟨.word,false⟩]

def ABI (k : Kind) (w : C.Views.Public.Wrapper) : Prop :=
  w.inputs = inputs k ∧ w.outputs = [.word] ∧ w.bounds = [] ∧ (k = .cancel → w.status = .one)

instance : Decidable (ABI k w) := by unfold ABI; infer_instance

structure Certificate (k : Kind) (text : String) (r : Request) (g : Checked) (name : String) where
  product : Product r g name
  root : CheckedProc
  found : product.program.findProc? name = some root
  plan : Plan k product.program root
  wrapper : Native.ViewC.Public root r.symbol false product.output
  form : ABI k wrapper.wrapper
  channel : Port k plan text product.module_ product.output.unit
  paths : Valid k plan channel.toPort wrapper.wrapper.target

abbrev ClientPort (k : Kind) (b : Plan k p q) (m : Native.Module) (u : C.TranslationUnit) :=
  C.Callback.Lines.Port u VisitLines.symbol (profile m (wire k b).1.decl) (profile m (wire k b).2.decl)

def prepare (k : Kind) (b : Plan k p q) (m : Native.Module) (u : C.TranslationUnit) :
    Result (ClientPort k b m u) := do
  let targets := wire k b
  let i ← C.Callback.inspect u VisitLines.symbol (profile m targets.1.decl) (profile m targets.2.decl)
  let some l := C.Callback.Lines.port i | throw "incompatible byte-view callback"
  return l

def connect (k : Kind) (b : Plan k p q) (text : String) (m : Native.Module) (u : C.TranslationUnit) :
    Result (Port k b text m u) := do
  let some l := (←prepare k b m u).link text | throw "incompatible visit_lines C implementation"
  return l

def read (k : Kind) (text : String) (product : Product r g name) : Result (Certificate k text r g name) := do
  match eq : product.program.findProc? name with
  | none => throw ("missing root " ++ name)
  | some q =>
    let some plan := source k product.program q | throw ("expected line client " ++ name)
    let port ← connect k plan text product.module_ product.output.unit
    let wrapper ← Native.ViewC.inspect q r.symbol false product.output
    if h : ABI k wrapper.wrapper ∧ Valid k plan port.toPort wrapper.wrapper.target then
      return ⟨product,q,eq,plan,wrapper,h.1,port,h.2⟩
    throw ("different callback, public wrapper or client paths for " ++ name)

def certify (k : Kind) (text : String) (r : Request) (g : Checked) (name : String) := do
  read k text (←produce r g name)

end Lines

end Vive.Compiler.Rendered.Callbacks
