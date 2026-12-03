-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Owners.Checker
import Vive.C.Mapped.Owners.Words
import Vive.Compiler.ValueABI.Rendered

/-! Public word tuples can have a managed worker behind the ordinary
C adapter. Check the wrapper and the allocator-aware body in the
same issued unit. Optimization carries an explicit path from the
selected source to the paired instruction graph. -/
namespace Vive.Compiler.Rendered.Owners

open Core
open Core.Native.MappedC.Bodies (Context inputs results unitInventory)
open C.Scalar (TupleAdapter)
open ValueABI (WordFrame)
open ValueABI.Rendered (Schema)

def Form (w : Context) (a : TupleAdapter) (n k : Nat) :=
  C.Mapped.Words.calls a w.worker ∧ WordFrame w.proc.decl n k ∧
  (∀ p ∈ inputs w.proc, p.1 < n ∧ p.2 = .word) ∧
  (∀ i ∈ List.range k, (n+i,.word) ∈ results w.proc true)
instance : Decidable (Form w a n k) := by unfold Form; infer_instance

structure Worker (s : Schema) (a : TupleAdapter) (unit : C.TranslationUnit) (graph : Checked) (name : String) where
  cert : Core.Native.MappedC.Owners.Certificate (unitInventory graph unit) (name,a.target)
  form : Form cert.root a s.arity s.width

def worker (s : Schema) (a : TupleAdapter) (unit : C.TranslationUnit) (graph : Checked) (name : String) :
    Result (Worker s a unit graph name) := do
  let cert ← Core.Native.MappedC.Owners.certify (unitInventory graph unit) (name,a.target)
  if ok : Form cert.root a s.arity s.width then return ⟨cert,ok⟩
  throw "expected a managed C worker with a public word frame"

structure Selected (s : Schema) (a : TupleAdapter) (unit : C.TranslationUnit) (graph : Checked) (name : String) where
  target : Checked
  path : Rendered.Path graph name target
  body : Worker s a unit target name

def select (s : Schema) (a : TupleAdapter) (unit : C.TranslationUnit) (g : Checked) (name : String)
    (plan : Candidate) : Result (Selected s a unit g name) := do
  let inspect := fun q (_ : Typing.Notes) => worker s a unit q name
  if let .ok direct := worker s a unit g name then return ⟨g,.direct,direct⟩
  let link ← composeWith g (← plan.graph.get) name a.target unit inspect plan.choices.get
  return ⟨link.target.graph,.optimized link.optimization,link.image⟩

structure Image (s : Schema) (g : Checked) (name : String) (byValue : Bool) (output : Result C.Export) where
  product : C.Export
  emitted : output = .ok product
  text : String
  last : product.unit.definitions.getLast? = some text
  public_ : ValueABI.Rendered.Image text product.symbol byValue s.arity s.width []
  proc : CheckedProc
  found : g.findProc? name = some proc
  frame : WordFrame proc.decl s.arity s.width
  preflight : s.Input proc
  selected : Selected s public_.adapter product.unit g name

def read (s : Schema) (g : Checked) (name : String) (byValue : Bool) (output : Result C.Export)
    (plan : Candidate) : Result (Image s g name byValue output) := do
  match h : g.findProc? name with
  | none => throw "missing original managed procedure"
  | some proc =>
    if frame : WordFrame proc.decl s.arity s.width then
      let input ← s.check proc
      match output with
      | .error why => throw why
      | .ok product =>
        match last : product.unit.definitions.getLast? with
        | none => throw "missing public word wrapper"
        | some text =>
          let wrap ← ValueABI.Rendered.inspect text product.symbol byValue s.arity s.width
          let selected ← select s wrap.adapter product.unit g name plan
          return ⟨product,rfl,text,last,wrap,proc,h,frame,input,selected⟩
    else throw "expected word inputs followed by fresh word results"

end Vive.Compiler.Rendered.Owners
