-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Storage.Access

/-!
# Type of a scalar or object expression

The size operator inspects its argument type without loading the
object. The conditional operator converts the chosen value to the
type selected from both alternatives, even with an uninitialized
object in its unselected alternative.
-/
namespace Vive.C.Storage

def Ty.ofNumber : Scalar.CType → Ty
  | .fixed r => .named ((if r.signed then "int" else "uint") ++ toString r.bits ++ "_t")
  | .wide => .named "__int128"
  | .uwide => .named "__uint128_t"
  | .boolean => .named "bool"

private def kind : Result → Ty
  | .lvalue l => l.ty
  | .rvalue (.number v) => .ofNumber v.ty
  | .rvalue (.object name _) => .named name
  | .rvalue (.pointer p) => .ptr p.ty p.readOnly

private def numeric (ts : Types) (t : Ty) : Option Scalar.CType := do
  let .number s := (← ts.layout t).form | none
  return s

private def target (ts : Types) (t : Ty) : Option Ty := do
  match (← ts.layout t).form with
  | .array ty _ | .pointer ty _ => return ty
  | _ => none

private def common (ts : Types) (a b : Ty) : Option Ty := do
  if let some x := numeric ts a then
    return .ofNumber (x.common (← numeric ts b))
  guard (ts.same a b)
  return a

private def resultType (ts : Types) (op : Scalar.Binary) (a b : Ty) : Option Ty := do
  if (target ts a).isSome && (numeric ts b).isSome && (op == .add || op == .sub) then return a
  if (target ts b).isSome && (numeric ts a).isSome && op == .add then return b
  return .ofNumber (op.type (← numeric ts a) (← numeric ts b))

/-- Scalar helpers interpreted over the typed storage operands. -/
def scalarResult? (name : String) : Option Ty :=
  if name == "vv_select32" then some (.named "uint32_t")
  else if name == "vv_word_index" then some .sizeT
  else if ["vv_word_min","vv_word_max","vv_select"].contains name || (Scalar.Counter.parse? name).isSome then some .u64
  else none

def typeOf (ctx : Context α) (s : α) : Term → Option Ty
  | .literal v => some (.ofNumber v.ty)
  | .name id => (ctx.variable_ s id).map kind
  | .null => some (.ptr .void false)
  | .field x name => do return (← ctx.types.field (← typeOf ctx s x) name).ty
  | .index src _ | .deref src => do target ctx.types (← typeOf ctx s src)
  | .address src => do return .ptr (← typeOf ctx s src) false
  | .unary .logicalNot _ | .logical .. => some (.ofNumber .int)
  | .unary _ src => do return .ofNumber (← numeric ctx.types (← typeOf ctx s src)).promote
  | .binary op x y => do resultType ctx.types op (← typeOf ctx s x) (← typeOf ctx s y)
  | .assign dst _ => typeOf ctx s dst
  | .then_ _ y => typeOf ctx s y
  | .conditional _ yes no => do common ctx.types (← typeOf ctx s yes) (← typeOf ctx s no)
  | .cast t _ => some t
  | .size .. | .measure .. | .offset .. => some .sizeT
  | .bump x .. => typeOf ctx s x
  | .initializer name .. => some (.named name)
  | .invoke fn _ => scalarResult? fn

end Vive.C.Storage
