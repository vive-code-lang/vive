-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered
import Vive.Core.Native.ScalarC.Hosted.Routes

/-! Link ordinary scalar worker blocks and actual foreign adapters to
    a source graph that supplies the declared word provider interface. -/
namespace Vive.Compiler.Rendered.Hosted
open Core
open Native.ScalarC.Hosted (catalog Covers)

abbrev Chain (source optimized : Checked) (root symbol : String) (unit : C.TranslationUnit)
    (decls : Option (List String) := none) :=
  Rendered.Chain source optimized root symbol unit (fun p n => Native.ScalarC.Hosted.Image (catalog source) p root symbol unit n decls) .byValue

structure Certified (source optimized : Checked) (root symbol : String) (unit : C.TranslationUnit)
    (decls : Option (List String) := none) where
  covered : Covers (catalog source) source
  chain : Chain source optimized root symbol unit decls

def compose (source optimized : Checked) (root symbol : String) (unit : C.TranslationUnit)
    (decls : Option (List String) := none) (choices : List Optimization.Worker := []) : Result (Certified source optimized root symbol unit decls) := do
  let env := catalog source
  if h : Covers env source then
    let chain ← composeWith source optimized root symbol unit
      (fun p n => Native.ScalarC.Hosted.inspectUnit env p root symbol unit n decls) choices .byValue
    return ⟨h,chain⟩
  else throw "incompatible source declarations of a provider"

structure Issued (source : Checked) (l : Native.Lowering) (root : String) where
  unit : C.TranslationUnit
  rendered : l.render = .ok unit
  checked : Certified source l.graph root (l.toModule.symbol root) unit

def verify (source : Checked) (l : Native.Lowering) (root : String) (product := Emitted.read l) :
    Result (Issued source l root) := do
  let ⟨u,h⟩ ← product
  return ⟨u,h,← compose source l.graph root (l.toModule.symbol root) u (choices := Optimization.choices l)⟩

end Vive.Compiler.Rendered.Hosted
