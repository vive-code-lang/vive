-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Objects.Cleanup
import Vive.C.Storage.Execution

/-! Interpretation of an aggregate-bearing block using the C types
and automatic variable bindings of its enclosing worker. -/
namespace Vive.C.Service.Body.Objects
open Vive.C.Storage (Ty Types Value Arguments)

private def scalar (name : String) (xs : List Value) : Option Value := do
  let numbers ← xs.mapM Value.asNumber
  match name,numbers with
  | "vv_select",[test,y,n] => return .number (Scalar.selectWord test y n)
  | "vv_word_min",[x,y] => return .number (Scalar.extremeWord false x y)
  | "vv_word_max",[x,y] => return .number (Scalar.extremeWord true x y)
  | "vv_word_index",[x] => return .word (Core.intWord x.val)
  | _,[x] => return .number ((← Scalar.Counter.parse? name).apply x)
  | _,_ => none

private def library (cat : Storage.Catalog) (w : World) (allow : Bool) (name : String)
    (args : Arguments) (xs : List Value) : Outcome := do
  let ts := cat.types
  if let some (k,m) := resize? name then return ← resize ts w allow k m args xs
  match name,xs with
  | "vv_slice_open",_ => slice ts w xs
  | "vv_slots_change_one",[.pointer p,i,put] => occupancy ts w name p (← i.asNat) (← put.truth)
  | "vv_slots_has",[.pointer p,i] | "vv_slots_vacant",[.pointer p,i] | "vv_slots_vacate",[.pointer p,i] =>
    occupancy ts w name p (← i.asNat) false
  | "vv_slots_occupy",[.pointer p,i] => occupancy ts w name p (← i.asNat) true
  | _,[.pointer p] => return (.object "void" #[],← release cat name w p)
  | _,_ => return (← scalar name xs,w)

def context (allow : Bool) (f : Frame) : Storage.Context World where
  types := f.fn.types
  variable_ := binding f
  load := load f.fn.types
  store := store f.fn.types
  invoke w := library f.fn.catalog w allow

private def invoke (a : Active) (code : Storage.Block) (allow : Bool) : Option Status := do
  let (label,w) ← code.run (context allow a.frame) a.world
  return a.jump w label

def run (a : Active) (code : Storage.Block) : Effect (Option Status) :=
  if code.calls (fun name => (resize? name).isSome) then .allocate none (invoke a code)
  else .fixed (invoke a code true)

end Vive.C.Service.Body.Objects
