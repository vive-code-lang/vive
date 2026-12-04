-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Rendered.Adapter
import Vive.Compiler.ValueABI.Preflight
import Vive.Compiler.Rendered.Export
import Vive.Core.Native.ScalarC.Unit
import Vive.C.Export

/-!
# C workers with tuple results

Check the worker called by the public function in the same emitted
translation unit. Its parameters match the ordered inputs and fresh
results of a word frame. A nominal value export also carries a witness
for the nominal preflight in that worker.
-/
namespace Vive.Compiler.ValueABI.Rendered
open Core
open Vive.C.Scalar
open Vive.Compiler.Rendered.Groups (Mode)

structure Body (a : TupleAdapter) (n k : Nat) (graph : Checked) (root : String) (u : C.TranslationUnit) (mode : Mode := .single)
    (family : Native.ScalarC.BodyFamily := mode.family) (vacantOnRefusal := true) where
  image : Native.ScalarC.Image graph root a.target u (family graph root a.target u)
  called : a.Calls image.definition.worker
  frame : WordFrame image.proc.decl n k vacantOnRefusal
  vacant : ∀ v ∈ image.proc.decl.locals, v.live = false ∧ v.byteSource.isNone
  typed : ∃ notes, Typing.WellTyped graph root notes

def inspectBody (a : TupleAdapter) (n k : Nat) (graph : Checked) (root : String) (u : C.TranslationUnit)
    (types := Typing.certify graph root) (mode : Mode := .single) : Result (Body a n k graph root u mode) := do
  let typed ← types.mapError (·.reason)
  let build ← mode.read graph root a.target u typed.val
  let image := build typed.property
  if fits : a.Calls image.definition.worker ∧ WordFrame image.proc.decl n k ∧
      ∀ v ∈ image.proc.decl.locals, v.live = false ∧ v.byteSource.isNone then
    return ⟨image,fits.1,fits.2.1,fits.2.2,typed.val,typed.property⟩
  throw s!"{a.name}: C worker parameters, results or entry state differ from the word signature"

/-- A public word tuple can come from a nominal declaration with an
input preflight or a framed worker with an explicit word arity. -/
inductive Schema where
  | nominal (sig : Signature env fn)
  | framed (arity width : Nat)

instance : CoeHead (Signature env fn) Schema := ⟨.nominal⟩

def Schema.arity : Schema → Nat
  | .nominal sig => sig.inputs.width
  | .framed n _ => n

def Schema.width : Schema → Nat
  | .nominal sig => sig.output.width
  | .framed _ k => k

def Schema.args (sig : Schema) (w : Words) := entryArgs sig.arity (sig.arity+sig.width) w

abbrev Schema.Input (q : CheckedProc) : Schema → Type
  | .nominal sig => Preflight sig q
  | .framed .. => Unit

def Schema.check (q : CheckedProc) : (sig : Schema) → Result (sig.Input q)
  | .nominal sig => (preflight sig q).mapError Failure.explain
  | .framed .. => .ok ()

structure Call (sig : Schema) (graph : Checked) (root : String) (value : Bool) (action : Result C.Export) (mode : Mode := .single) where
  product : C.Export
  emitted : action = .ok product
  text : String
  last : product.unit.definitions.getLast? = some text
  public_ : Image text product.symbol value sig.arity sig.width []
  body : Body public_.adapter sig.arity sig.width graph root product.unit mode
  input : sig.Input body.image.proc

/-- Reconstruct the same literal selections as the isolated worker reader.
    The public adapter identifies the worker in the emitted unit. -/
structure Lowered (sig : Schema) (graph : Checked) (root : String) (value : Bool) (action : Result C.Export) (mode : Mode := .single) where
  proposal : Checked
  target : Typing.Reconstruction proposal root (CallFrame.infer proposal)
  call : Call sig target.graph root value action mode
  recovered : proposal = Compiler.Rendered.Literals.candidate graph root call.public_.adapter.target call.product.unit

variable {sig : Schema}

/-- Retain the selected original procedure and the checked path to
the graph used to verify the worker. -/
structure Origin (source target : Checked) (root : String) (n k : Nat) where
  proc : CheckedProc
  selected : source.findProc? root = some proc
  physical : WordFrame proc.decl n k
  path : Compiler.Rendered.Path source root target

def Body.origin (b : Body a n k graph root unit mode) : Origin graph graph root n k :=
  ⟨b.image.proc,b.image.selected,b.frame,.direct⟩

def compare (source target : Checked) (root : String) (n k : Nat) (choices : List Optimization.Worker := []) :
    Except Optimization.Failure (Origin source target root n k) := do
  match selected : source.findProc? root with
  | none => throw ⟨root,none,"missing source worker"⟩
  | some original =>
    if h : WordFrame original.decl n k then
      return ⟨original,selected,h,.optimized (← Optimization.validate source target root (choices := choices))⟩
    throw ⟨root,none,"original frame differs from the declared words"⟩

abbrev Link (code : Lowered sig graph root value action mode) (source : Checked) :=
  Origin source code.target.graph root sig.arity sig.width

def link (code : Lowered sig graph root value action mode) (source : Checked) (choices : List Optimization.Worker := []) :
    Except Optimization.Failure (Link code source) :=
  compare source code.target.graph root sig.arity sig.width choices

/-- The report distinguishes the direct, optimized and intermediate
proofs. The intermediate witness carries the missing source link. -/
inductive Witness (sig : Schema) (source target : Checked) (root : String)
    (style : Bool) (action : Result C.Export) (mode : Mode := .single) where
  | direct (call : Call sig source root style action mode)
  | optimized (code : Lowered sig target root style action mode) (proof : Link code source)
  | intermediate (code : Lowered sig target root style action mode) (missing : Optimization.Failure)

def verify (sig : Schema) (source target : Checked) (root : String)
    (style : Bool) (action : Result C.Export) (types := Typing.certify source root) (mode : Mode := .single)
    (choices : List Optimization.Worker := []) : Result (Witness sig source target root style action mode) := do
  match action with
  | .error why => throw why
  | .ok product =>
    match last : product.unit.definitions.getLast? with
    | none => throw "missing public definition"
    | some text =>
      let pub_ ← inspect text product.symbol style sig.arity sig.width
      let read := fun g notes => inspectBody pub_.adapter sig.arity sig.width g root product.unit notes mode
      let issue (g : Checked) (body : Body pub_.adapter sig.arity sig.width g root product.unit mode)
          (input : sig.Input body.image.proc) : Call sig g root style (.ok product) mode :=
        ⟨product,rfl,text,last,pub_,body,input⟩
      if let .ok body := read source types then
        if let .ok input := sig.check body.image.proc then return .direct (issue source body input)
      let proposal := Compiler.Rendered.Literals.candidate target root pub_.adapter.target product.unit
      let typed ← (Typing.reconstruct proposal root (CallFrame.infer proposal)).mapError (·.reason)
      let body ← read typed.graph (.ok ⟨typed.notes,typed.checked.typed⟩)
      let call := issue typed.graph body (← sig.check body.image.proc)
      let code : Lowered sig target root style (.ok product) mode := ⟨proposal,typed,call,rfl⟩
      match link code source choices with
      | .ok proof => return .optimized code proof
      | .error why => return .intermediate code why

def Witness.product : Witness sig s t root style action mode → C.Export
  | .direct c => c.product
  | .optimized code _ | .intermediate code _ => code.call.product

theorem Witness.emitted (w : Witness sig s t root style action mode) : action = .ok w.product := by
  cases w with
  | direct c => exact c.emitted
  | optimized c _ | intermediate c _ => exact c.call.emitted

end Vive.Compiler.ValueABI.Rendered
