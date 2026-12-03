-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered
import Vive.Core.Native.ScalarC.Product
import Vive.Core.Native.ScalarC.Unit

/-! Link a typed optimized graph to every function reached by a
    scalar C call. All definitions come from the supplied unit. -/
namespace Vive.Compiler.Rendered.Groups
open Core Native.ScalarC

/-- How many Core instructions can a single labeled C block implement? -/
inductive Mode where
  | single | paired

def Mode.width : Mode → Nat
  | .single => 1
  | .paired => 2

abbrev Mode.rules : Mode → Group.Extra p texts
  | .single => Group.Closed
  | .paired => Product.rule

def Mode.inspect (p : Checked) (root symbol : String) (unit : C.TranslationUnit) (notes : Typing.Notes) :
    (mode : Mode) → Result (Group.Image p root symbol unit notes mode.rules)
  | .single => Group.inspectUnit p root symbol unit notes
  | .paired => Product.inspect p root symbol unit notes

abbrev Mode.family (mode : Mode) : BodyFamily :=
  fun p name sym u q w => Bodies p name sym u q w mode.rules

def Mode.read (mode : Mode) (p : Checked) (name sym : String) (u : C.TranslationUnit) (n : Typing.Notes) :
    Result (Typing.WellTyped p name n → UnitImage p name sym u mode.rules) :=
  match mode with
  | .single => inspectBodies p name sym u n
  | .paired => do
    let g ← Product.inspect p name sym u n
    return fun typed => .linked g typed

abbrev Chain (source optimized : Checked) (root symbol : String) (unit : C.TranslationUnit) (mode : Mode := .single) :=
  Rendered.Chain source optimized root symbol unit (fun p notes => Group.Image p root symbol unit notes mode.rules)

def compose (source optimized : Checked) (root symbol : String) (unit : C.TranslationUnit) (mode : Mode := .single)
    (choices : List Optimization.Worker := []) :
    Result (Chain source optimized root symbol unit mode) :=
  composeWith source optimized root symbol unit (fun p notes => mode.inspect p root symbol unit notes) choices

structure Issued (source : Checked) (l : Native.Lowering) (root : String) (mode : Mode := .single) where
  unit : C.TranslationUnit
  rendered : l.render = .ok unit
  chain : Chain source l.graph root (l.toModule.symbol root) unit mode

def verify (source : Checked) (l : Native.Lowering) (root : String) (mode : Mode := .single)
    (product := Emitted.read l) :
    Result (Issued source l root mode) := do
  let ⟨u,h⟩ ← product
  return ⟨u,h,← compose source l.graph root (l.toModule.symbol root) u mode (Optimization.choices l)⟩

end Vive.Compiler.Rendered.Groups
