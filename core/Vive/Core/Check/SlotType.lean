-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Lookup
import Vive.Core.IR.ObjectQueries

/-! Formation of types in declared slots, generated slots and layout queries. -/
namespace Vive.Core.Check

mutual
def validType (record : String → Result Record) (params : List String) (scopedSlot : Bool) : Ty → Result Unit
  | .word | .octet | .integer _ | .fp _ | .owner => pure ()
  | .boolean => pure ()
  | .host _ => throw "a borrowed host view cannot be stored or used as a type argument"
  | .span => throw "a borrowed span cannot be stored or used as a type argument"
  | .bytes | .mutbytes | .packedBytes .. => throw "a borrowed byte view cannot be stored or used as a type argument"
  | .ref _ => throw "a borrowed reference cannot be stored or used as a type argument"
  | .view .. | .slice _ => throw "a borrowed slice cannot be stored or used as a type argument"
  | .var n => unless params.contains n do throw s!"unknown type parameter '{n}'"
  | .named n args => do
    let r ← record n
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
def validTypeArgs (record : String → Result Record) (params : List String) : List Ty → Result Unit
  | [] => pure ()
  | ty :: rest => do validType record params false ty; validTypeArgs record params rest
end

def validTy (p : Program) := validType (findRecord p)

def checkHostKind (p : Program) : HostView.Kind → Result Unit
  | .record name | .slice (.record name) => do
    let record ← findRecord p name
    unless record.isHostView do throw s!"'{name}' must name a borrowed host record"
  | .text | .slice .text => pure ()

def checkSlotType (p : Program) (params : List String) (ty : Ty)
    (objects : Option (ObjectShape.Admissions p.records) := none) : Result Unit :=
  match ty with
  | .host kind => checkHostKind p kind
  | .span | .bytes | .mutbytes | .packedBytes .. | .slice .bytes => pure ()
  | .view _ t => do
    validTy p params false t
    ObjectShape.validateIn objects t
  | .ref t | .slice t => validTy p params false t
  | t => validTy p params true t

end Vive.Core.Check
