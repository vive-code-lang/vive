-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Cells
import Vive.C.Floating.Exact

/-! A scalar fragment can address integer cells and read-only owner
lengths. Narrow integer cells use the typed object's representation. -/
namespace Vive.C.Service.Body
open Mapped.Body (Vars)
open Scalar (Place)

def locate (vs : Vars) (lvalue : Place) : Nat :=
  if let some i := vs.id? lvalue then 2*i+1 else
  match lvalue with
  | .field p "len" => (vs.id? p).elim 0 (fun i => 2*i+2)
  | _ => 0

def contents (f : Frame) (w : World) (id : Nat) : Option Scalar.Cell := do
  guard (id ≠ 0)
  let i := (id-1)/2
  if id%2 = 1 then
    let declared := (f.vars : Vars).type? i
    if declared == some .word then
      let value := (get w f i).bind Datum.scalar
      return ⟨.u64,value.map (fun x => (x.toNat : Int)),true⟩
    let some (.object name) := declared | none
    let ty ← Storage.integer? name
    let value := (get w f i).bind fun d => do
      let .stored t bs := d | none
      return (← (← Storage.decode f.fn.types t bs).asNumber).val
    return ⟨ty,value,true⟩
  let b ← buffer w f i
  return ⟨.u64,some b.count,false⟩

def eval (f : Frame) (w : World) (e : Scalar.Expr) : Option UInt64 := do
  let values := (Scalar.State.enter [] (contents f w)).lookup (locate f.vars)
  let x ← e.eval values
  return Core.intWord x.val

def arg (f : Frame) (w : World) : Core.IR.Arg → Option UInt64
  | .lit n => some n
  | .reg i => (get w f i).bind Datum.scalar

private def complete (a : Active) (step : Scalar.Exit) : Option Status := do
  let f := a.frame
  let mut w := a.world
  for v in f.vars do
    if v.ty == .word then
      let x ← step.store (2*v.slot+1)
      if let some n := x.contents then w ← set w f v.slot (.word (Core.intWord n))
    else if let .object _ := v.ty then
      if let some {ty := scalar,contents := some n,..} := step.store (2*v.slot+1) then
        let ty := storageType v.ty
        w ← set w f v.slot (.stored ty (← Storage.encode f.fn.types ty (.number ⟨scalar,n⟩)))
  return a.jump w step.label

def fragment (a : Active) (part : Scalar.Fragment) : Option Status :=
  (part.exec (locate a.frame.vars) (contents a.frame a.world)).bind (complete a)

def floating (a : Active) (part : Floating.Fragment) : Option Status :=
  (part.exact (locate a.frame.vars) (contents a.frame a.world)).bind (complete a)

end Vive.C.Service.Body
