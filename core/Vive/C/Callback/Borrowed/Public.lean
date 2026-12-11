-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Borrowed.Layout
import Vive.C.Views.Public.Guards
import Vive.C.Views.Admission
import Vive.C.Scalar.Adapter.Parser

/-! Read the public function of a borrowed callback client. A scalar input uses the ordinary scalar adapter grammar. A reference input points to a checked single-word repr C object and is subject to alignment, addressability and separation tests. Both entries stage a private word and condition its publication on the worker’s return. -/
namespace Vive.C.Callback.Borrowed

structure Public where
  name : String
  target : String
  record : Option String
  tests : List Views.Test
  deriving DecidableEq,Repr

namespace Public

private def checked (adapter : Scalar.Adapter) (record : Option String) (tests : List Views.Test) : Option Public := do
  let [arg] := adapter.inputs | none
  guard (arg.ty == .u64 && !arg.pointer && adapter.result == .u64 && adapter.checks.isEmpty)
  return ⟨adapter.name,adapter.target,record,tests⟩

private def geometry (u : TranslationUnit) (name : String) : Option Unit := do
  let d ← Objects.Declarations.lookup (Objects.Declarations.registry u.declarations) name
  let .record _ [field] := d.form | none
  guard (field.type_ == "uint64_t" && d.geometry.size == 8 && d.geometry.alignment == 8 && d.geometry.offsets == [0])

def reference := Views.Region.view 0 false
def output := Views.Region.result 0

private def extent (ptr stage : String) : Views.Guards.Extent
  | .name source :: .symbol "," :: .name "sizeof" :: .symbol "*" :: .name item :: ts => do
    guard (source == item)
    if source == ptr then some (reference,ts) else if source == stage then some (output,ts) else none
  | _ => none

private def tests_ (ty ptr out : String) (ts : Scalar.Tokens) : Option (List Views.Test × Scalar.Tokens) := do
  let read := Views.Guards.parse (extent ptr out) (Scalar.Header.consume "return false;")
  let ([],before,rest) := read ts | none
  let next ← Scalar.Header.consume ("if ((uintptr_t) " ++ ptr ++ " % alignof(" ++ ty ++ ")) return false;") rest
  let ([],after_,tail) := read next | none
  return (before ++ after_,tail)

private def pointer (u : TranslationUnit) (text : String) : Option Public := do
  let .name "bool" :: ts ← Scalar.Lexer.functionTokens text | none
  let (sym,[a,b],.symbol "{" :: ts) ← Scalar.Parser.functionHeadWith (Callback.Parser.formal false) ts | none
  guard (a.ty.immutable && a.ty.pointer && b.ty == stageType)
  let ty := a.ty.base
  guard (allDistinct (sym :: ty :: a.name :: b.name :: Views.Guards.helpers))
  geometry u ty
  let (tests,rest) ← tests_ ty a.name b.name ts
  let adapter ← Scalar.Parser.adapterBody sym [⟨.u64,a.name,false⟩,⟨.u64,b.name,true⟩] rest
  checked adapter (some ty) tests

def parse (u : TranslationUnit) : Option Public := do
  let text ← u.definitions.getLast?
  if let some w := Scalar.Parser.parseAdapter text then return ← checked w none []
  pointer u text

def params (u : TranslationUnit) (w : Public) := (Workers.find (Workers.program u) w.target).map (·.modes)
def regions (w : Public) := if w.record.isSome then [reference,output] else []
def fixed (a : Views.Addresses) := {a with size := fun _ => 8}
def aligned (w : Public) (a : Views.Addresses) := w.record.isNone || a.base 0 % 8 == 0
def Admits (w : Public) (a : Views.Addresses) := w.aligned a ∧ Views.Admitted (fixed a) w.regions

def pass (w : Public) (a : Views.Addresses) (helpers : Views.Helpers) :=
  w.aligned a && Views.passed (fixed a) w.tests helpers

theorem exact {w : Public} (layout : Views.Covers w.regions w.tests) (rt : Views.Helpers.Linked lib) :
    w.pass a lib ↔ w.Admits a := by simp [pass,Admits,layout.linked rt]

end Public

end Vive.C.Callback.Borrowed
