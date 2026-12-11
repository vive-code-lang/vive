-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Objects.Cleanup
import Vive.C.Service.Body.Objects.Search
import Vive.C.Service.Body.Objects.Representation
import Vive.C.Storage.Execution

/-! Interpretation of an aggregate-bearing block using the C types
and automatic variable bindings of its enclosing worker. -/
namespace Vive.C.Service.Body.Objects
open Vive.C.Storage (Ty Types Value Arguments)

private def scalar (name : String) (xs : List Value) : Option Value := do
  let numbers ← xs.mapM Value.asNumber
  match name,numbers with
  | "vv_select",[test,y,n] => return .number (Scalar.selectWord test y n)
  | "vv_select32",[test,y,n] => return .number (Scalar.converted .u32 (Scalar.selectWord test y n).val)
  | "vv_word_min",[x,y] => return .number (Scalar.extremeWord false x y)
  | "vv_word_max",[x,y] => return .number (Scalar.extremeWord true x y)
  | "vv_word_index",[x] => return .word (Core.intWord x.val)
  | _,[x] => return .number ((← Scalar.Counter.parse? name).apply x)
  | _,_ => none

def library (cat : Storage.Catalog) (w : World) (allow : Bool) (name : String)
    (args : Arguments) (xs : List Value) : Outcome := do
  let ts := cat.types
  if Views.Search.known name then return ← byteSearch cat w name xs
  if let some (k,m) := resize? name then return ← resize ts w allow k m args xs
  if name == "vv_compact_unread" || name == "vv_compact_slice_open" then return ← compact ts w name xs
  if name == "vv_slice_open" then return ← slice ts w xs
  if let [.pointer p] := xs then return (.object "void" #[],← release cat name w p)
  match name,xs with
  | "memcpy",[.pointer dst,.pointer src,n] | "memmove",[.pointer dst,.pointer src,n] =>
    copyBytes ts w dst src (← n.asNat) (name == "memcpy")
  | "VV_LITTLE_WORD",[bits,x] | "VV_BIG_WORD",[bits,x] => return (← wordOrder (name == "VV_BIG_WORD") (← bits.asNat) x,w)
  | "vv_slices_equal",[.pointer l,.pointer r,width] => sliceEqual ts w l r (← width.asNat)
  | "vv_copy_disjoint",[.pointer x,.pointer y,n] =>
    guard (x.ty == .u8 && y.ty == .u8)
    return (.object "void" #[],← bulk ts w w x 0 y 0 (← n.asNat) true)
  | "vv_slots_change_one",[.pointer p,i,put] => occupancy ts w p (← i.asNat) (.change (← put.truth))
  | "vv_slots_has",[.pointer p,i] => occupancy ts w p (← i.asNat) .has
  | "vv_slots_vacant",[.pointer p,i] => occupancy ts w p (← i.asNat) .vacant
  | "vv_slots_vacate",[.pointer p,i] => occupancy ts w p (← i.asNat) (.set false)
  | "vv_slots_occupy",[.pointer p,i] => occupancy ts w p (← i.asNat) (.set true)
  | _,_ =>
    if name.startsWith "vv_buffer_" then return ← dense ts w name args xs
    if name.startsWith "vv_slots_" then return ← sparse ts w name args xs
    return (← scalar name xs,w)

def context (allow : Bool) (f : Frame) : Storage.Context World where
  types := f.fn.types
  variable_ := binding f
  load := load f.fn.types
  store := store f.fn.types
  invoke w := library f.fn.catalog w allow

end Vive.C.Service.Body.Objects
