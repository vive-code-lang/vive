-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.State
import Vive.C.Mapped.Worker.Syntax

/-! A braced scalar statement has its own temporary cells. It can
read or write the integer objects declared in the outer function.
Recover their values in the host frame on leaving the scope. -/
namespace Vive.C.Mapped.Body

abbrev Cells := Nat → Option Datum

def put (s : Cells) (dst : Nat) (v : Datum) : Cells := fun i => if i == dst then some v else s i

def Vars.address (vs : Vars) (p : Scalar.Place) : Nat :=
  match vs.id? p with
  | some i => i
  | none => vs.foldl (fun n v => max n (v.slot+1)) 0

def payload : Datum → Option Int
  | .word n => some n.toNat
  | _ => none

def fixedPayload (r : Core.IntRep) : Datum → Option Int
  | .word n => some ((Core.IntRep.mk r.signed .u64).decode n)
  | _ => none

def physical (vs : Vars) (s : Cells) : Scalar.Store := fun i =>
  match vs.type? i with
  | some .word => some ⟨.u64,(s i).bind payload,true⟩
  | some (.fixed r) => some ⟨.fixed r,(s i).bind (fixedPayload r),true⟩
  | _ => none

def values (vs : Vars) (s : Cells) := (Scalar.State.enter [] (physical vs s)).lookup vs.address

def recover (s : Cells) (out : Scalar.Store) : Cells := fun i =>
  match (out i).bind Scalar.Cell.contents with
  | none => s i
  | some v => some (.word (Core.intWord v))

end Vive.C.Mapped.Body
