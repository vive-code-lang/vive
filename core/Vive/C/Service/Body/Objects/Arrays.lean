-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Objects.Memory

/-!
# Observed native array storage

A buffer has a live length and a capacity. A sparse store has an
additional byte of occupancy per element at the end of the same
allocation. The service's custom allocator selects the byte form of
the metadata. Reallocation gives the copied elements a new address.
-/
namespace Vive.C.Service.Body.Objects
open Vive.C.Storage (Ty Types Location Address Value Arguments)

abbrev Outcome := Option (Value × World)
def answer (w : World) (ok : Bool) : Outcome := some (.bool ok,w)

def numeric (ts : Types) (v : Value) (field : String) : Option Nat := do return ← (← v.field ts field).asNat
def address (ts : Types) (v : Value) (field : String) : Option Location := do return ← (← v.field ts field).asPointer

def fieldValue (ts : Types) (w : World) (obj : Location) (name : String) : Option Value := do
  load ts w (← obj.member ts name)

def elementType : Arguments → Option Ty
  | .cons (.size ty) .nil => some ty
  | .cons _ tail => elementType tail
  | .nil => none

def rawPointer (a : Address) : Value := .pointer ⟨.void,a,false⟩

inductive Kind where
  | dense | sparse
  deriving DecidableEq

def Kind.typeName : Kind → String | .dense => "vv_buffer" | .sparse => "vv_slots"

def Kind.descriptor (k : Kind) (id : Option Nat) (len cap stride : Nat) : Option Value := do
  let data := id.elim Address.null (fun i => .whole (.elements i) (cap*stride))
  let flags := id.elim Address.null (fun i => ⟨.elements i,cap*stride,cap*(stride+1),cap*stride⟩)
  let ptrs := match k with
    | .dense => [rawPointer data]
    | .sparse => [rawPointer data,.pointer ⟨.u8,flags,false⟩]
  Value.record [] k.typeName (ptrs ++ [.nat len,.nat cap])

def allocation (ptr : Location) : Option (Option Nat) := do
  guard (ptr.addr.pos == 0)
  match ptr.addr.base with
  | .null => return none
  | .elements id => return some id
  | _ => none

def reclaim (w : World) (id : Option Nat) : Option World := do
  let some i := id | return w
  guard (w.regions[i]?.join.isSome)
  return {w with regions := w.regions.set! i none}

def disposeArray (ts : Types) (kind : Kind) (w : World) (ptr : Location) : Option World := do
  guard (ptr.ty == .named kind.typeName)
  let p ← (← fieldValue ts w ptr "data").asPointer
  let w ← reclaim w (← allocation p)
  store ts w ptr (← kind.descriptor none 0 0 0)

inductive Resize where
  | init | zeroed | reserve | shrink
  deriving DecidableEq

def Resize.fresh (mode : Resize) := mode == .init || mode == .zeroed

def resize? : String → Option (Kind × Resize)
  | "vv_buffer_init" => some (.dense,.init)
  | "vv_buffer_zeroed" => some (.dense,.zeroed)
  | "vv_buffer_reserve" => some (.dense,.reserve)
  | "vv_buffer_shrink_to" => some (.dense,.shrink)
  | "vv_slots_init" | "vv_slots_init_runs" => some (.sparse,.init)
  | "vv_slots_reserve" | "vv_slots_reserve_runs" => some (.sparse,.reserve)
  | _ => none

private def resized (old : Region) (count : Nat) : Region :=
  if old.flags then
    let data := old.data.fold (init := {}) fun (out : Std.HashMap Nat Storage.Data) i v =>
      out.insert (if i < old.count then i else i-old.count+count) v
    {old with count,data}
  else if count < old.count then
    {old with count,zeroed := min count old.zeroed,data := old.data.filter (fun i _ => i < count)}
  else {old with count}

def previous (ts : Types) (kind : Kind) (w : World) (v : Value) (elem : Ty) :
    Option (Region × Option Nat × Nat) := do
  let id ← allocation (← address ts v "data")
  let cap ← numeric ts v "cap"
  let len ← numeric ts v "len"
  let flags := kind == .sparse
  let r ← match id with
    | none => some {elem,count := 0,flags : Region}
    | some i => w.regions[i]?.join
  guard (len ≤ cap && r.count == cap && ts.same r.elem elem && r.flags == flags)
  return (r,id,len)

private def Resize.commit (mode : Resize) (old : Region) (len target : Nat) : Nat × Region :=
  if mode == .zeroed then (target,{old with count := target,zeroed := target}) else (len,resized old target)

def resize (ts : Types) (w : World) (allow : Bool) (kind : Kind) (mode : Resize)
    (args : Arguments) (values : List Value) : Outcome := do
  let [.pointer ptr,n,b] := values | none
  guard (ptr.ty == .named kind.typeName)
  let elem ← elementType args
  let size ← ts.size elem
  guard ((← b.asNat) == size)
  let count ← n.asNat
  let fresh := mode.fresh
  let initial ← if fresh then kind.descriptor none 0 0 size else load ts w ptr
  let (old,id,len) ← previous ts kind w initial elem
  let cap := old.count
  let target := if mode == .shrink then min cap (max count len) else max cap count
  if target == cap then
    if fresh then return ← answer (← store ts w ptr initial) true
    return ← answer w true
  if target == 0 then return ← answer (← disposeArray ts kind w ptr) true
  let bytes := target * (size + (if old.flags then 1 else 0))
  if !allow || 2^64 ≤ bytes then return ← answer w false
  let w ← reclaim w id
  let next := mode.commit old len target
  let v ← kind.descriptor (some w.regions.size) next.1 target size
  let w := {w with regions := w.regions.push (some next.2)}
  answer (← store ts w ptr v) true

def slice (ts : Types) (w : World) (values : List Value) : Outcome := do
  let [.pointer dst,.pointer src,len,base,n,s] := values | none
  let i ← base.asNat
  let count ← n.asNat
  if i+count > (← len.asNat) then return ← answer w false
  let offset := i*(← s.asNat)
  let addr ← if count == 0 then some Address.null else src.addr.add offset
  let result ← Value.record ts "vv_slice" [.pointer ⟨.void,addr,true⟩,.nat count]
  answer (← store ts w dst result) true

/-- Queries and conditional changes refuse an out-of-range index.
    The unchecked setters require an addressable slot. -/
inductive SlotOp where
  | has | vacant | change (put : Bool) | set (put : Bool)

private def updateSlot (ts : Types) (w : World) (obj : Value) (ptr used : Location) (put : Bool) : Outcome := do
  let n ← (obj.field ts "len").bind Value.asWord
  let w ← store ts w used (.bool put)
  let len ← ptr.member ts "len"
  answer (← store ts w len (.word (if put then n+1 else n-1))) true

def occupancy (ts : Types) (w : World) (ptr : Location) (index : Nat) (op : SlotOp) : Outcome := do
  let obj ← load ts w ptr
  let cap ← numeric ts obj "cap"
  if index ≥ cap then
    if op matches .set _ then none else answer w false
  else
    let used ← (address ts obj "used").bind (·.index ts index)
    let marked ← (load ts w used).bind Value.truth
    match op with
    | .has => answer w marked
    | .vacant => answer w !marked
    | .change put => if marked == put then answer w false else updateSlot ts w obj ptr used put
    | .set put => updateSlot ts w obj ptr used put

end Vive.C.Service.Body.Objects
