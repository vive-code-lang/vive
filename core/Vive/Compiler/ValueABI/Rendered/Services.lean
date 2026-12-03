-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Rendered
import Vive.Compiler.Rendered.Hosted
import Vive.Compiler.Rendered.HostedExport
import Vive.Compiler.Rendered.Motion

/-! A public tuple of words backed by ordinary C workers and
    external providers. The same source and optimized frames have
    the same input/output convention, and all providers resolve to
    staged adapters and prototypes from the emitted product. -/
namespace Vive.Compiler.ValueABI.Rendered.Services
open Core C.Scalar
open Native.ScalarC.Hosted (catalog)
open Compiler.Rendered.Hosted (Certified compose)
open Compiler.Rendered.Profiles (Partner partner)
open Compiler.Rendered.Target (output)
variable {src tgt : Checked} {root : String}

structure Call (src tgt : Checked) (root : String) (n k : Nat) (style : Bool) (action : Result C.Export) where
  product : C.Export
  emitted : action = .ok product
  wrapper : String
  last : product.unit.definitions.getLast? = some wrapper
  public_ : Image wrapper product.symbol style n k []
  certified : Certified src tgt root public_.adapter.target product.unit (some product.unit.declarations)
  original : WordFrame certified.chain.original.decl n k false
  frame : WordFrame certified.chain.image.root.proc.decl n k false
  vacant : ∀ v ∈ certified.chain.image.root.proc.decl.locals, v.live = false ∧ v.byteSource.isNone
  called : public_.adapter.Calls certified.chain.image.root.worker

def Call.body (c : Call src tgt root n k style action) :
    Body c.public_.adapter n k c.certified.chain.target.graph root c.product.unit .single
      (Compiler.Rendered.Hosted.Body (catalog src)) false :=
  let link := c.certified.chain
  let typed := link.target.checked.typed
  ⟨link.image.asImage ⟨_,link.image,typed,rfl,rfl⟩,c.called,c.frame,c.vacant,_,typed⟩

def read (src tgt : Checked) (root : String) (n k : Nat) (style : Bool) (action : Result C.Export)
    (choices : List Optimization.Worker := []) : Result (Call src tgt root n k style action) :=
  match action with
  | .error why => .error why
  | .ok product => do
    match last : product.unit.definitions.getLast? with
    | none => throw "missing public tuple definition"
    | some text =>
      let pub_ ← inspect text product.symbol style n k
      let link ← compose src tgt root pub_.adapter.target product.unit (some product.unit.declarations) choices
      let worker := link.chain.image.root
      if h : WordFrame link.chain.original.decl n k false ∧ WordFrame worker.proc.decl n k false ∧
          (∀ v ∈ worker.proc.decl.locals, v.live = false ∧ v.byteSource.isNone) ∧ pub_.adapter.Calls worker.worker then
        return ⟨product,rfl,text,last,pub_,link,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
      throw s!"{root}: incompatible public tuple frame"

structure Profiled (src tgt : Checked) (root : String) (n k : Nat) (style : Bool) (action : Result C.Export) where
  cold : Call src tgt root n k style (output false action)
  other : Partner Motion.Combined.family action cold.product cold.wrapper cold.public_.adapter.target
    cold.certified.chain.image.root.worker

def profiled (src tgt : Checked) (root : String) (n k : Nat) (style : Bool) (action : Result C.Export)
    (choices : List Optimization.Worker := []) : Result (Profiled src tgt root n k style action) := do
  let cold ← read src tgt root n k style (output false action) choices
  let other ← partner Motion.Combined.family action cold.product cold.wrapper cold.public_.adapter.target
    cold.certified.chain.image.root.worker
  return ⟨cold,other⟩

end Vive.Compiler.ValueABI.Rendered.Services
