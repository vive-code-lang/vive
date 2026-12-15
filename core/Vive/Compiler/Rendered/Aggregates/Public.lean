-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Aggregates
import Vive.Compiler.Rendered.MappedWords
import Vive.C.Mapped.Worker.Providers.Public

/-! The public scalar adapter and its worker group with private
    inline records. The public inputs and outputs are scalar words.
    Aggregate storage and provider stages belong to the workers. -/
namespace Vive.Compiler.Rendered.Aggregates.Public
open Core
open ValueABI (WordFrame)
open ValueABI.Rendered (Image)

structure Call (src low : Checked) (name : String) (n k : Nat) (style : Bool) (action : Result C.Export) where
  product : C.Export
  emitted : action = .ok product
  text : String
  last : product.unit.definitions.getLast? = some text
  public_ : Image text product.symbol style n k []
  worker : Certificate src low name public_.adapter.target product.unit (some product.unit.declarations)
  original : WordFrame worker.original.decl n k false
  form : MappedWords.Form worker.image.root public_.adapter n k

def read (src low : Checked) (name : String) (n k : Nat) (style : Bool) (action : Result C.Export)
    (choices : List Optimization.Worker := []) : Result (Call src low name n k style action) :=
  match action with
  | .error why => .error why
  | .ok product => do
    match last : product.unit.definitions.getLast? with
    | none => throw "missing public word definition"
    | some text =>
      let pub_ ← ValueABI.Rendered.inspect text product.symbol style n k
      let cert ← inspect src low name pub_.adapter.target product.unit (some product.unit.declarations) choices
      if h : WordFrame cert.original.decl n k false ∧ MappedWords.Form cert.image.root pub_.adapter n k then
        return ⟨product,rfl,text,last,pub_,cert,h.1,h.2⟩
      throw s!"{name}: incompatible aggregate worker frame"

end Vive.Compiler.Rendered.Aggregates.Public
