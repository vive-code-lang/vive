-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.TypeBound
import Vive.Core.IR.ProcInstance
import Vive.Core.IR.ResourceEffect

/-! Predicates describe the remaining requirements on a procedure and its type arguments. -/
namespace Vive.Core.Requirements

inductive Property where
  | dispose | mobile | sharedElement | key | order | duplicate | forget | cObject | integer | floating
  deriving DecidableEq, Inhabited, Repr, Hashable

def propertyOf : TypeBound → Property
  | .key => .key
  | .order => .order
  | .integer => .integer
  | .floating => .floating

def Property.name : Property → String
  | .duplicate => "copy"
  | .forget => "forget"
  | .dispose => "dispose"
  | .mobile => "mobile"
  | .sharedElement => "sharedElement"
  | .key => "key"
  | .order => "ord"
  | .cObject => "cObject"
  | .integer => "integer"
  | .floating => "float"

def Property.ofName? (name : String) : Option Property :=
  [Property.duplicate, .forget, .dispose, .mobile, .sharedElement, .key, .order, .cObject, .integer, .floating].find?
    (·.name == name)

theorem Property.ofName?_name (p : Property) : ofName? p.name = some p := by
  cases p <;> decide

/-- A stored integer literal belongs to the nominal domain. An operand
    literal need only fit its representation. Bit operations require all bits. -/
inductive IntegerLimit where
  | width | unrestricted
  | operand (value : Int)
  | stored (value : Int)
  deriving DecidableEq, Inhabited, Repr, Hashable

/-- Checked shifts keep a refinement. Wrapping and bit operations
    require every bit pattern. Both require a declared width. -/
def IntegerLimit.bits? (op : IntFn) : Option IntegerLimit :=
  if op matches .shiftL | .shiftR then some .width
  else if op.checked || op.compares || op == .set then none
  else some .unrestricted

def noWidth (ty : Ty) :=
  s!"domain '{ty.spelling}' has no bit width. Convert to word or a fixed-width integer"

def IntegerLimit.check (limit : IntegerLimit) (ty : Ty) : Result Unit := do
  let some domain := ty.intDomain? | throw s!"expected an integer, found {ty.spelling}"
  match limit with
  | .width | .unrestricted =>
    if ty matches .integer (.interval ..) then throw (noWidth ty)
    if (limit matches .unrestricted) && !domain.unrestricted then
      throw "bit operations require an unrestricted integer result"
  | .stored n | .operand n =>
    let admitted := if limit matches .stored _ then domain else .full domain.rep
    unless admitted.contains n do throw s!"'{n}' is outside {admitted.spelling}"

inductive Predicate where
  | property (kind : Property) (type : Ty)
  | integerLimit (type : Ty) (limit : IntegerLimit)
  | binding (call : ProcInstance)
  | workerSafe (call : ProcInstance)
  | isolated (call : ProcInstance)
  | restricted (call : ProcInstance) (policy : Effects.Policy)
  | sharedBank (call : ProcInstance) (position : Nat)
  | disposeOnFault (call : ProcInstance) (type : Ty)
  /-- Padding depends on the full substituted layout, including sibling fields. -/
  | bytePlain (type : Ty)
  deriving DecidableEq, Inhabited, Repr, Hashable

/-- Transform the value types and procedure applications in a requirement. -/
@[inline] def Predicate.map (type : Ty → Ty) (call : ProcInstance → ProcInstance) : Predicate → Predicate
  | .property kind ty => .property kind (type ty)
  | .integerLimit ty limit => .integerLimit (type ty) limit
  | .bytePlain ty => .bytePlain (type ty)
  | .binding app => .binding (call app)
  | .workerSafe app => .workerSafe (call app)
  | .isolated app => .isolated (call app)
  | .restricted app policy => .restricted (call app) policy
  | .sharedBank app i => .sharedBank (call app) i
  | .disposeOnFault app ty => .disposeOnFault (call app) (type ty)

def Predicate.subst (bindings : List (String × Ty)) (goal : Predicate) : Predicate :=
  goal.map (·.subst bindings) (·.subst bindings)

end Vive.Core.Requirements
