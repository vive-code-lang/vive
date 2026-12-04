-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Callbacks.Binding
import Vive.C.Callback.Borrowed.Public
import Vive.C.Callback.Borrowed.Supplied

/-! Certify a borrowed callback and its client from the source-selected plan, actual provider signature, trampoline, worker definitions, record layouts and public return adapter. The supplied host can optionally close the weighted client by binding its concrete initializer and forwarding call. -/
namespace Vive.Compiler.Rendered.Callbacks

open Core
open Reference.Library
open Reference.Library.BorrowedCallback (Kind)
open C.Callback.Borrowed (Public Names Port)
namespace Borrowed

abbrev Plan (k : Kind) (p : Checked) (q : CheckedProc) := BorrowedCallback.Plan k (Inspect.declarations p) p q
abbrev Binding (plan : Plan k p q) (m : Native.Module) (u : C.TranslationUnit) :=
  Port k u (BorrowedCallback.symbol k) (profile m plan.root.visit.call.callee.decl) (profile m plan.binding.proc.decl)

def connect (plan : Plan k p q) (m : Native.Module) (u : C.TranslationUnit) : Result (Binding plan m u) := do
  let i ← C.Callback.inspect u (BorrowedCallback.symbol k)
    (profile m plan.root.visit.call.callee.decl) (profile m plan.binding.proc.decl)
  let some l := C.Callback.Borrowed.bind k i | throw "incompatible borrowed callback types"
  return l

def object (k : Kind) (names : Names) := match k with
  | .weigh => none
  | .read => some names.type_

structure Wrapper (k : Kind) (sym : String) (u : C.TranslationUnit) (names : Names) where
  header : Public
  parsed : Public.parse u = some header
  named : header.name = sym
  layout : header.record = object k names
  args : header.params u = some (names.entry k)
  checks : C.Views.Covers header.regions header.tests

def wrapper (k : Kind) (sym : String) (u : C.TranslationUnit) (n : Names) : Option (Wrapper k sym u n) :=
  match eq : Public.parse u with
  | none => none
  | some w =>
    if h : w.name = sym ∧ w.record = object k n ∧ w.params u = some (n.entry k) ∧ C.Views.Covers w.regions w.tests then
      some ⟨w,eq,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
    else none

structure Client (k : Kind) (p : Checked) (q : CheckedProc) (m : Native.Module) (u : C.TranslationUnit) (root : String) where
  plan : Plan k p q
  port : Binding plan m u
  body : C.Callback.Borrowed.Client port root

def validate (plan : Plan k p q) (m : Native.Module) (u : C.TranslationUnit) (root : String) :
    Result (Client k p q m u root) := do
  let l ← connect plan m u
  if h : C.Callback.Borrowed.Client l root then return ⟨plan,l,h⟩
  throw ("different callback or client paths for " ++ root)

structure Certificate (k : Kind) (r : Request) (g : Checked) (root : String) where
  product : Product r g root
  proc : CheckedProc
  found : product.program.findProc? root = some proc
  target : String
  client : Client k product.program proc product.module_ product.output.unit target
  public_ : Wrapper k r.symbol product.output.unit client.port.names
  selected : public_.header.target = target

def read (k : Kind) (p : Product r g name) : Result (Certificate k r g name) := do
  match eq : p.program.findProc? name with
  | none => throw ("missing root " ++ name)
  | some q =>
    let some plan := BorrowedCallback.select? k (Inspect.declarations p.program) p.program q | throw ("expected borrowed client " ++ name)
    let target := p.module_.symbol name
    let b ← validate plan p.module_ p.output.unit target
    let some w := wrapper k r.symbol p.output.unit b.port.names | throw ("wrong public form for " ++ name)
    if hit : w.header.target = target then return ⟨p,q,eq,target,b,w,hit⟩
    throw ("different public worker at " ++ name)

def certify (k : Kind) (r : Request) (g : Checked) (name : String) := do read k (←produce r g name)

abbrev Host (b : Certificate .weigh r g name) (text : String) :=
  C.Callback.Borrowed.Host.Implementation text b.product.output.unit (BorrowedCallback.symbol .weigh) b.client.port.names.element

def host (b : Certificate .weigh r g name) (text : String) : Option (Host b text) :=
  C.Callback.Borrowed.Host.inspect text b.product.output.unit (BorrowedCallback.symbol .weigh) b.client.port.names.element

end Borrowed

end Vive.Compiler.Rendered.Callbacks
