-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Rendered.Adapter
import Vive.Compiler.ValueABI.Preflight
import Vive.Compiler.Rendered
import Vive.C.Export

/-!
# C workers with tuple results

Check the worker called by the public function in the same emitted
translation unit. Its parameters match the ordered inputs and fresh
results of a word frame. A direct value export also carries a witness
for the nominal preflight in that worker.
-/
namespace Vive.Compiler.ValueABI.Rendered
open Core
open Vive.C.Scalar

structure Body (a : TupleAdapter) (n k : Nat) (graph : Checked) (root : String) (u : C.TranslationUnit) where
  image : Native.ScalarC.Image graph root a.target u
  called : a.Calls image.definition.worker
  frame : WordFrame image.proc.decl n k
  vacant : ∀ v ∈ image.proc.decl.locals, v.live = false ∧ v.byteSource.isNone
  typed : ∃ notes, Typing.WellTyped graph root notes

def inspectBody (a : TupleAdapter) (n k : Nat) (graph : Checked) (root : String) (u : C.TranslationUnit)
    (types := Typing.certify graph root) : Result (Body a n k graph root u) := do
  let image ← Native.ScalarC.inspectUnit graph root a.target u
  if fits : a.Calls image.definition.worker ∧ WordFrame image.proc.decl n k ∧
      ∀ v ∈ image.proc.decl.locals, v.live = false ∧ v.byteSource.isNone then
    let typed ← types.mapError (·.reason)
    return ⟨image,fits.1,fits.2.1,fits.2.2,typed.val,typed.property⟩
  throw s!"{a.name}: C worker parameters, results or entry state differ from the word signature"

structure Call (sig : Signature env fn) (graph : Checked) (root : String) (value : Bool) (action : Result C.Export) where
  product : C.Export
  emitted : action = .ok product
  text : String
  last : product.unit.definitions.getLast? = some text
  public_ : Image text product.symbol value sig.inputs.width sig.output.width []
  body : Body public_.adapter sig.inputs.width sig.output.width graph root product.unit
  input : Preflight sig body.image.proc

def inspectCall (sig : Signature env fn) (graph : Checked) (root : String) (value : Bool)
    (action : Result C.Export) (types := Typing.certify graph root) : Result (Call sig graph root value action) := do
  match action with
  | .error why => throw why
  | .ok product =>
    match last : product.unit.definitions.getLast? with
    | none => throw "missing public definition"
    | some text =>
      let public_ ← inspect text product.symbol value sig.inputs.width sig.output.width
      let body ← inspectBody public_.adapter sig.inputs.width sig.output.width graph root product.unit types
      let input ← (preflight sig body.image.proc).mapError Failure.explain
      return ⟨product,rfl,text,last,public_,body,input⟩

/-- Reconstruct initialization evidence on the lowered graph before
matching its instructions to the actual C function. -/
structure Lowered (sig : Signature env fn) (graph : Checked) (root : String) (value : Bool) (action : Result C.Export) where
  target : Typing.Reconstruction graph root (CallFrame.infer graph)
  call : Call sig target.graph root value action

def lowered (sig : Signature env fn) (graph : Checked) (root : String) (value : Bool) (action : Result C.Export) :
    Result (Lowered sig graph root value action) := do
  let target ← (Typing.reconstruct graph root (CallFrame.infer graph)).mapError (·.reason)
  let typed := target.checked
  let call ← inspectCall sig target.graph root value action (.ok ⟨target.notes,typed.typed⟩)
  return ⟨target,call⟩

variable {sig : Signature env fn}

structure Link (code : Lowered sig graph root value action) (source : Checked) where
  proc : CheckedProc
  selected : source.findProc? root = some proc
  physical : WordFrame proc.decl sig.inputs.width sig.output.width
  optimized : Optimization.Certificate source code.target.graph root

def link (code : Lowered sig graph root value action) (source : Checked) :
    Except Optimization.Failure (Link code source) := do
  match selected : source.findProc? root with
  | none => throw ⟨root,none,"missing source worker"⟩
  | some original =>
    if h : WordFrame original.decl sig.inputs.width sig.output.width then
      let optimized ← Optimization.validate source code.target.graph root
      return ⟨original,selected,h,optimized⟩
    throw ⟨root,none,"original frame differs from the declared words"⟩

def Link.chain {code : Lowered sig graph root value action} (proof : Link code source) :
    Compiler.Rendered.Chain source graph root code.call.public_.adapter.target code.call.product.unit :=
  ⟨proof.proc,proof.selected,code.target,proof.optimized,code.call.body.image⟩

/-- The report distinguishes the direct, optimized and intermediate
proofs. The intermediate witness carries the missing source link. -/
inductive Witness (sig : Signature env fn) (source target : Checked) (root : String)
    (style : Bool) (action : Result C.Export) where
  | direct (call : Call sig source root style action)
  | optimized (code : Lowered sig target root style action) (proof : Link code source)
  | intermediate (code : Lowered sig target root style action) (missing : Optimization.Failure)

def verify (sig : Signature env fn) (source target : Checked) (root : String)
    (style : Bool) (action : Result C.Export) (types := Typing.certify source root) :
    Result (Witness sig source target root style action) := do
  if let .ok c := inspectCall sig source root style action types then return .direct c
  let code ← lowered sig target root style action
  match link code source with
  | .ok proof => return .optimized code proof
  | .error why => return .intermediate code why

def Witness.product : Witness sig s t root style action → C.Export
  | .direct c => c.product
  | .optimized code _ | .intermediate code _ => code.call.product

theorem Witness.emitted (w : Witness sig s t root style action) : action = .ok w.product := by
  cases w with
  | direct c => exact c.emitted
  | optimized c _ | intermediate c _ => exact c.call.emitted

end Vive.Compiler.ValueABI.Rendered
