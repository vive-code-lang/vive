-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Rendered.Adapter
import Vive.Compiler.ValueABI
import Vive.Compiler.RenderedFloating.Hosted.Optimized
import Vive.C.Floating.Adapter

/-!
# Binding the public word tuple to its mixed numerical workers

The wrapper supplies live words in order and addresses a staged
cell for each new result. It checks the required pointer ranges
before invoking the linked private worker. The source frame declares
each result live on success. The same check handles a status-only
function with zero fresh slots. The reader accepts either the direct
selected graph or its validated optimizer reconstruction.
-/

namespace Vive.Compiler.RenderedFloating.Hosted

open Core Native.FloatingC.Hosted
open ValueABI (WordFrame)
open Rendered (Request)

structure TupleHeader (prod : C.Export) where
  inputs : Nat
  width : Nat
  byValue : Bool
  text : String
  member : text ∈ prod.unit.definitions
  strict : Bool
  adapter : C.Scalar.TupleAdapter
  parsed : C.Floating.Parser.parseTuple text = some (strict,adapter)
  shape : ValueABI.Rendered.Shape adapter prod.symbol byValue inputs width []

def header? (prod : C.Export) : Option (TupleHeader prod) :=
  prod.unit.definitions.reverse.attach.findSome? fun ⟨text,member⟩ => do
    let ⟨(strict,a),read⟩ ← (C.Floating.Parser.parseTuple text).attach
    let shape ← ValueABI.Rendered.checkShape a prod.symbol a.byValue a.inputs.length a.count []
    return ⟨_,_,_,text,List.mem_reverse.mp member,strict,a,read,shape.down⟩

structure IssuedTuple (p : Checked) (root : String) (out : Result C.Export) where
  product : C.Export
  emitted : out = .ok product
  header : TupleHeader product
  image : Native.FloatingC.Hosted.Image p root header.adapter.target product.unit
  called : header.adapter.Calls image.worker
  frame : WordFrame image.proc.decl header.inputs header.width false
  guarded : header.strict ∨ image.primitives.isEmpty
  linked : Linked p product.unit.declarations

def readTuple (p : Checked) (root : String) (out : Result C.Export) : Result (IssuedTuple p root out) := do
  match out with
  | .error why => throw why
  | .ok product =>
    let some h := header? product | throw "missing mixed tuple wrapper"
    let image ← Native.FloatingC.Hosted.inspect p root h.adapter.target product.unit
    if ok : h.adapter.Calls image.worker ∧ WordFrame image.proc.decl h.inputs h.width false ∧
        (h.strict ∨ image.primitives.isEmpty) ∧ Linked p product.unit.declarations then
      return ⟨product,rfl,h,image,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩
    else throw "inconsistent word tuple frame, C signature or provider declarations"

abbrev TupleComparison (p : Checked) (n : String) (out : Result C.Export) :=
  Optimized p n (fun g => IssuedTuple g n out) (fun a => a.image.proc)

def compareTuple (p q : Checked) (name : String) (out : Result C.Export) (choices : List Optimization.Worker := []) :
    Result (TupleComparison p name out) := do
  let product ← out
  let some h := header? product | throw "missing mixed tuple wrapper"
  compare p q name h.adapter.target product.unit (fun a => a.image.proc) (readTuple · name out) choices

end Vive.Compiler.RenderedFloating.Hosted
