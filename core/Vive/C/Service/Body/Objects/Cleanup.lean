-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Objects.Arrays
import Vive.C.Service.Body.Owners

/-! Execute finalizers in declaration order, descending over live
elements when the C loop does so. Only the visited fields must contain
initialized values. The finalizer resolves its child by C symbol. -/
namespace Vive.C.Service.Body.Objects
open Vive.C.Storage (Ty Types Location Value Catalog Visit Cleanup)

abbrev Release := World → Location → Option World

namespace Finalizer

def owner (ts : Types) (w : World) (p : Location) : Option World := do
  guard (ts.same p.ty (.named "vv_owner"))
  let (w,h) ← dispose w (← Handle.unpack ts (← load ts w p))
  store ts w p (← h.pack ts)

def dataAt (ts : Types) (w : World) (p : Location) (ty : Ty) (index : Nat) : Option Location := do
  let data ← fieldValue ts w p "data"
  let src ← (← data.convert ts (.ptr ty false) true).asPointer
  src.index ts index

def descending (step : World → Nat → Option World) (start : Nat) : Nat → World → Option World
  | 0,w => some w
  | n+1,w => do descending step start n (← step w (start+n))

def visit (ts : Types) (o : Visit) (call : Release) (w : World) (p : Location) : Option World := do
  let read := fun obj id => do (← fieldValue ts w obj id).asNat
  let each := fun elem coll (w : World) (i : Nat) => do call w (← dataAt ts w coll elem i)
  match o with
  | .field path => call w (← path.foldlM (Location.member ts) p)
  | .array count =>
    let arr ← p.member ts "data"
    let .array ty n := arr.ty | none
    guard (count ≤ n)
    let data := {arr with ty}
    descending (fun w i => do call w (← data.index ts i)) 0 count w
  | .dense elem =>
    let n ← read p "len"
    let loc ← p.member ts "len"
    descending (fun w i => do each elem p (← store ts w loc (.nat i)) i) 0 n w
  | .sparse elem =>
    if (← read p "len") == 0 then return w
    let flags ← (← fieldValue ts w p "used").asPointer
    let skip := fun (w : World) (i : Nat) => do
      let v ← load ts w (← flags.index ts i)
      if (← v.truth) then each elem p w i else return w
    descending skip 0 (← read p "cap") w
  | .unread elem =>
    let src ← p.member ts "storage"
    let start ← read p "read"
    descending (each elem src) start ((← read src "len")-start) w
  | .kept elem =>
    descending (each elem (← p.member ts "storage")) 0 (← read p "kept") w

def invoke (cat : Catalog) : Nat → String → Release
  | _, "vv_owner_drop",w,p => owner cat.types w p
  | _, "vv_buffer_free",w,p => disposeArray cat.types .dense w p
  | _, "vv_slots_free",w,p => disposeArray cat.types .sparse w p
  | n+1,name,w,p => do
    let d ← cat.cleanup.find? (·.name == name)
    guard (cat.types.same d.ty p.ty)
    d.body.foldlM (fun w op => visit cat.types op.visit (invoke cat n op.fn) w p) w
  | 0,_,_,_ => none

end Finalizer

/-- Embedded finalizer calls are acyclic. The total table size
bounds the depth of an acyclic chain of child symbols. -/
def release (cat : Catalog) := Finalizer.invoke cat cat.cleanup.length

end Vive.C.Service.Body.Objects
