-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Aggregates.Staged
import Vive.Compiler.Rendered.MappedWords
import Vive.C.Mapped.Worker.Providers.Public

/-! The public scalar adapter and its worker group with private
    inline records. The public inputs and outputs are scalar words.
    Aggregate storage and provider stages belong to the workers. -/
namespace Vive.Compiler.Rendered.Aggregates.Public
open Core
open Native.MappedC.Bodies (Context)
open ValueABI.Rendered (Image)

def Form (w : Context) (a : C.Scalar.TupleAdapter) (n k : Nat) :=
  C.Mapped.Words.calls a w.worker ∧ w.proc.decl.args.length = n+k ∧ MappedWords.Transfers w n k

instance : Decidable (Form w a n k) := by unfold Form; infer_instance

structure Call (src low : Checked) (name : String) (n k : Nat) (style : Bool) (action : Result C.Export) where
  product : C.Export
  emitted : action = .ok product
  text : String
  last : product.unit.definitions.getLast? = some text
  domains : Staged.Domains
  public_ : Image text product.symbol style n k (Staged.tests domains)
  worker : Certificate src low name public_.adapter.target product.unit (some product.unit.declarations)
  original : Staged.InputFrame worker.original.decl public_.adapter.inputs n k
  declared : domains = Staged.bounds worker.original.decl ∧ Staged.Declared public_.adapter.inputs domains
  form : Form worker.image.root public_.adapter n k

def read (src low : Checked) (name : String) (n k : Nat) (style : Bool) (action : Result C.Export)
    (choices : List Optimization.Worker := []) : Result (Call src low name n k style action) :=
  match action with
  | .error why => .error why
  | .ok product => do
    match last : product.unit.definitions.getLast? with
    | none => throw "missing public word definition"
    | some text =>
      let some q := src.findProc? name | throw "unknown source procedure"
      let domains := Staged.bounds q.decl
      let pub_ ← ValueABI.Rendered.inspect text product.symbol style n k (Staged.tests domains)
      let cert ← inspect src low name pub_.adapter.target product.unit (some product.unit.declarations) choices
      if h : Staged.InputFrame cert.original.decl pub_.adapter.inputs n k ∧
          (domains = Staged.bounds cert.original.decl ∧ Staged.Declared pub_.adapter.inputs domains) ∧
          Form cert.image.root pub_.adapter n k then
        return ⟨product,rfl,text,last,domains,pub_,cert,h.1,h.2.1,h.2.2⟩
      throw s!"{name}: incompatible aggregate worker frame"

end Vive.Compiler.Rendered.Aggregates.Public
