-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer
import Vive.C.Statement

namespace Vive.Core.Native.Integer

private def constant (n : Int) : String :=
  if n < 0 then s!"(-INT64_C({(-n-1).toNat}) - 1)" else s!"UINT64_C({n.toNat})"

/-- Only refinements need a test when the C parameter already has the
    declared width. Compare in a common signed type, including for u64. -/
def invalid (d : IntDomain) (x : String) : List String :=
  (if d.lo == d.rep.lower then [] else [s!"(__int128)({x}) < {constant d.lo}"]) ++
  (if d.hi == d.rep.upper then [] else [s!"(__int128)({x}) > {constant d.hi}"])

private def cast (r : IntRep) (x : String) := "((" ++ r.ctype ++ ")(" ++ x ++ "))"

/-- Wrapping arithmetic uses unsigned operands before C integer promotions.
    The destination conversion selects the low bits. -/
def expression (op : IntOp) (x y : String) : String :=
  let a := cast op.src x
  let b := cast op.src y
  let u := "(uint64_t)" ++ a
  let v := "(uint64_t)" ++ b
  let shift := s!"({v} & {op.src.bits - 1})"
  match op.fn with
  | .set | .cast | .bits => cast op.dst.rep a
  | .add | .wrapAdd => cast op.dst.rep s!"{u} + {v}"
  | .sub | .wrapSub => cast op.dst.rep s!"{u} - {v}"
  | .mul | .wrapMul => cast op.dst.rep s!"{u} * {v}"
  | .neg => cast op.dst.rep s!"UINT64_C(0) - {u}"
  | .div => s!"({a} / {b})"
  | .rem => if op.src.signed then s!"({b} == -1 ? 0 : {a} % {b})" else s!"({a} % {b})"
  | .band => s!"({a} & {b})" | .bor => s!"({a} | {b})" | .xor => s!"({a} ^ {b})"
  | .shiftL | .shl => cast op.dst.rep s!"{u} << {shift}"
  | .shiftR | .shr => s!"({a} >> {shift})"
  | .eq => s!"({a} == {b})" | .lt => s!"({a} < {b})" | .le => s!"({a} <= {b})"

/-- Stage the result so overflow or a refinement refusal preserves the
    destination even when it is an input. The builtins operate on mathematical
    integers and test representability in the pointed-to type. -/
def checked (op : IntOp) (x y dst : String) (refused : C.Statement) : C.Statement := Id.run do
  let a := cast op.src x
  let b := cast op.src y
  let reject := fun (test : String) => "if (" ++ test ++ ") " ++ refused ++ " "
  let overflow := fun fn lhs rhs => reject ("__builtin_" ++ fn ++ "_overflow(" ++ lhs ++ ", " ++ rhs ++ ", &value)")
  let compute : C.Statement := match op.fn with
    | .cast => overflow "add" a "0"
    | .neg => overflow "sub" "0" a
    | .add => overflow "add" a b
    | .sub => overflow "sub" a b
    | .mul => overflow "mul" a b
    | .shiftL | .shiftR =>
      reject s!"(uint64_t){b} >= {op.src.bits}" ++
        (if op.fn == .shiftL then overflow "mul" a s!"(UINT64_C(1) << ((uint64_t){b} & 63))"
         else C.Statement.text ("value = " ++ expression op x y ++ "; "))
    | _ =>
      let division : C.Statement := if op.fn == .div && op.src.signed then
        reject s!"{a} == {constant op.src.lower} && {b} == -1" else ""
      reject (b ++ " == 0") ++ division ++ "value = " ++ expression op x y ++ "; "
  return "{ " ++ op.dst.rep.ctype ++ " value; " ++ compute ++
    C.Statement.join "" ((invalid op.dst "value").map reject) ++ dst ++ " = value; }"

end Vive.Core.Native.Integer
