-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Record
import Vive.Core.Result

/-! Type formation needs only a lookup of nominal declarations. -/
namespace Vive.Core.Check

@[inline] def requireRecord (name : String) (found : Option Record) : Result Record :=
  found.elim (.error s!"unknown record '{name}'") .ok

theorem requireRecord_iff : requireRecord n found = .ok r ↔ found = some r := by
  cases found <;> simp [requireRecord]

mutual
def validType (record : String → Option Record) (params : List String) (scopedSlot : Bool) : Ty → Result Unit
  | .word | .octet | .integer _ | .fp _ | .owner => pure ()
  | .boolean => pure ()
  | .host _ => throw "a borrowed host view cannot be stored or used as a type argument"
  | .span => throw "a borrowed span cannot be stored or used as a type argument"
  | .bytes | .mutbytes | .packedBytes .. => throw "a borrowed byte view cannot be stored or used as a type argument"
  | .ref _ => throw "a borrowed reference cannot be stored or used as a type argument"
  | .view .. | .slice _ => throw "a borrowed slice cannot be stored or used as a type argument"
  | .var n => unless params.contains n do throw s!"unknown type parameter '{n}'"
  | .named n args => do
    let r ← requireRecord n (record n)
    if scopedSlot && !r.vtable.isEmpty then throw s!"'{n}' requires a borrowed interface receiver"
    if r.isHostView then throw "borrowed host records require a call-scoped slot"
    unless args.length == r.params.length do throw s!"'{n}' expects {r.params.length} type arguments"
    if r.isScoped && !scopedSlot then
      throw s!"scoped record '{n}' cannot be stored or used as a type argument"
    validTypeArgs record params args
  | .destination e =>
    if scopedSlot then validType record params false e
    else throw "a destination needs its exact arena view"
  | .arrayPrefix _ e =>
    if scopedSlot then validType record params false e
    else throw "an array prefix cannot be stored or used as a type argument"
  | .destinations e | .array _ e | .cell e | .buf e | .slots e | .compact e => validType record params false e

/-- Type arguments must be storable even when the enclosing slot is scoped. -/
def validTypeArgs (record : String → Option Record) (params : List String) : List Ty → Result Unit
  | [] => pure ()
  | ty :: rest => do validType record params false ty; validTypeArgs record params rest
end

def checkHostKind (find : String → Option Record) : HostView.Kind → Result Unit
  | .record name | .slice (.record name) => do
    let record ← requireRecord name (find name)
    unless record.isHostView do throw s!"'{name}' must name a borrowed host record"
  | .text | .slice .text => pure ()

/-- Only a local slot can hold a partially filled array. -/
def completeType : Ty → Result Unit
  | .arrayPrefix .. => throw "an array prefix must be a local slot"
  | _ => pure ()

end Vive.Core.Check
