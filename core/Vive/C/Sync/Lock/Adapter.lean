-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Provider
import Vive.C.Service.Body.Parser

/-! Resolve word and buffer members in the supplied unit. A buffer occupies the three 64-bit fields of its checked descriptor. Adapter operands resolve to parameters or disjoint local stages of the declared prototype. The two branch copy lists update every field of an owned descriptor together. -/
namespace Vive.C.Sync.Lock

open Callback.Workers (Part Layout Code Mode Shape Actual Frame Block Object Call)
open Scalar.Foreign (Copies)
open Scalar (Tokens)

private def member (f : Storage.Field) (i : Nat) : Option Part := do
  guard (f.name == Mapped.Body.memberName i)
  match f.ty with
  | .named "uint64_t" => some .word
  | .named "vv_buffer" => some .buffer
  | _ => none

private def aggregate (item : String × Storage.Layout) : Option (String × List Part) := do
  let .record name parts := item.2.form | none
  guard (name == item.1)
  let fs ← parts.zipIdx.mapM fun (f,i) => member f i
  guard (fs.contains .buffer && item.2.size == 8*(fs.map Part.width).sum)
  return (name,fs)

def layout (ds : List String) : Layout :=
  let cat := Service.Body.Parser.catalog ds
  {Callback.Workers.layout ds with aggregates := some (cat.types.filterMap aggregate)}

private def mode (layout : Layout) : Tokens → Option (Mode × Tokens)
  | .name ty :: rest => do
    let t : Shape ← match ty with
      | "uint64_t" => some .word
      | "vv_buffer" => layout.shape "vv_buffer"
      | _ => none
    if let .symbol "*" :: ts := rest then return (⟨t,true⟩,ts)
    return (⟨t,false⟩,rest)
  | _ => none

private def variable_ (p : Callback.Formal) : Scalar.Variable := ⟨.u64,p.name,p.ty.pointer⟩

private def copies (vs : Frame) (args : List Actual) (xs : Copies) : Option (List Callback.Workers.Assignment) := do
  let fields ← xs.mapM fun (i,j) => do
    let (_,dst) ← vs[i]?
    let actual ← args[j]?
    guard (actual.mode.pointer && dst.mutable_ && dst.shape == actual.mode.shape)
    return Callback.Workers.Parser.copies dst.start actual.start dst.shape
  return fields.flatten

def adapter (l : Layout) (ds : List String) (text : String) : Option Code := do
  let decl := Callback.Workers.Parser.declarations false
  let r ← Scalar.Foreign.Parser.seen decl.signature decl.locals text
  guard (r.status :: r.symbol :: (r.params ++ r.locals).map (·.name)).Nodup
  let modes ← Callback.Workers.modes l r.params
  let vars ← Callback.Workers.allocate l 0 (r.params ++ r.locals)
  let args ← r.args.mapM (Callback.Workers.actual vars)
  let proto ← Scalar.Foreign.declarationWith (mode l) ds r.symbol
  guard (args.map (·.mode) == proto && Callback.Workers.separate args)
  guard (args.all fun a => a.mode.pointer == decide (a.start ≥ Callback.Workers.width modes))
  let (a,b) ← Scalar.Foreign.Parser.exits (r.params.map variable_) r.args r.status r.rest
  let yes ← copies vars args a
  let no ← copies vars args b
  let call_ := Call.mk ⟨r.symbol,args,"yes","no"⟩ none none
  let blocks := [("request",Block.call call_),("yes",.set yes "success"),("no",.set no "failure"),
    ("success",.ret .success),("failure",.ret .failure)]
  let extent := (vars.map (·.2.shape.width)).sum
  return ⟨{name := r.name,params := r.params,locals := r.locals,entry := "request",blocks},modes,extent,false⟩

end Vive.C.Sync.Lock
