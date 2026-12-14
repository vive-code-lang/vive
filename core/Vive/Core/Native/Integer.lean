-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer
import Vive.C.Statement

namespace Vive.Core.Native.Integer

def constant (n : Int) : String :=
  if n < 0 then s!"(-INT64_C({(-n-1).toNat}) - 1)" else s!"UINT64_C({n.toNat})"

def lowerTest? (d : IntDomain) : Option Int :=
  if d.lo == d.rep.lower then none else some d.lo

def upperTest? (d : IntDomain) : Option Int :=
  if d.hi == d.rep.upper then none else some d.hi

def cast (r : IntRep) (x : String) := "((" ++ r.ctype ++ ")(" ++ x ++ "))"

/-- Each surviving bound fits the same representation as the value. -/
def invalid (d : IntDomain) (x : String) : List String :=
  if d.hi < d.lo then ["1"] else
  let bound := fun n => cast d.rep (constant n)
  ((lowerTest? d).map fun n => s!"({x}) < {bound n}").toList ++
  ((upperTest? d).map fun n => s!"({x}) > {bound n}").toList

def quotient (a b : String) := s!"({a} / {b})"

def remainder (zeroOnNegOne : Bool) (a b : String) :=
  if zeroOnNegOne then s!"({b} == -1 ? 0 : {a} % {b})" else s!"({a} % {b})"

def shiftCount (mask : Nat) (b : String) := s!"((uint64_t){b} & {mask})"

def shiftRight (mask : Nat) (a b : String) := s!"({a} >> {shiftCount mask b})"

/-- Work modulo a power of two at least as wide as the result, using
    an unsigned type that C will not promote to signed int. -/
def wrapRep (d : IntRep) : IntRep :=
  if d.bits ≤ 32 then ⟨false,.u32⟩ else ⟨false,.u64⟩

def expression (op : IntOp) (x y : String) : String :=
  let a := cast op.src x
  let b := cast op.rightRep y
  let mask := op.src.bits - 1
  let dst := cast op.dst.rep
  let arithmetic := fun symbol =>
    let ty := if op.fn.checked then "(uint64_t)" else "(" ++ (wrapRep op.dst.rep).ctype ++ ")"
    dst ((ty ++ a) ++ symbol ++ (ty ++ b))
  match op.fn with
  | .set | .cast | .bits => dst a
  | .add | .wrapAdd => arithmetic " + "
  | .sub | .wrapSub => arithmetic " - "
  | .mul | .wrapMul => arithmetic " * "
  | .neg => dst s!"UINT64_C(0) - (uint64_t){a}"
  | .div => quotient a b
  | .rem => remainder op.src.signed a b
  | .band => s!"({a} & {b})" | .bor => s!"({a} | {b})" | .xor => s!"({a} ^ {b})"
  | .shiftL | .shl => dst s!"(uint64_t){a} << {shiftCount mask b}"
  | .shiftR | .shr => shiftRight mask a b
  | .eq => s!"({a} == {b})" | .lt => s!"({a} < {b})" | .le => s!"({a} <= {b})"

inductive Operand where
  | left | right | zero | scale (mask : Nat)

inductive Builtin where
  | add | sub | mul

inductive Stage where
  | overflow (fn : Builtin) (x y : Operand)
  | shiftRight (mask : Nat)
  | quotient
  | remainder (zeroOnNegOne : Bool)
  | convert

inductive Precheck where
  | none
  | count (limit : Nat)
  | divisor (min : Option Int)

/-- Lower one checked instruction to a guard followed by a computation
    in a temporary of the destination representation. The emitter and the
    model of native integer execution consume this same plan. -/
structure CheckedPlan where
  src : IntRep
  dst : IntDomain
  precheck : Precheck
  compute : Stage

def Precheck.rightRep (g : Precheck) (src : IntRep) : IntRep :=
  if g matches .count _ then IntDomain.word.rep else src

def CheckedPlan.rightRep (p : CheckedPlan) := p.precheck.rightRep p.src

def CheckedPlan.checksDivisor (p : CheckedPlan) : Bool :=
  p.precheck matches .divisor _

/-- Plain narrowing uses one overflow test. A refined target checks its
    interval directly so a narrowing cast never needs both kinds of test. -/
def CheckedPlan.checksSource (p : CheckedPlan) : Bool :=
  (p.compute matches .convert) && (p.src.bits <= p.dst.rep.bits || !p.dst.unrestricted)

/-- Only tighter bounds need a test. An empty intersection rejects every input. -/
def CheckedPlan.sourceDomain (p : CheckedPlan) : IntDomain :=
  ⟨p.src, max p.src.lower p.dst.lo, min p.src.upper p.dst.hi⟩

def checkedPlan? (op : IntOp) : Option CheckedPlan :=
  let plan := fun guard stage => some (CheckedPlan.mk op.src op.dst guard stage)
  match op.fn with
  | .cast => plan .none .convert
  | .neg => plan .none (.overflow .sub .zero .left)
  | .add => plan .none (.overflow .add .left .right)
  | .sub => plan .none (.overflow .sub .left .right)
  | .mul => plan .none (.overflow .mul .left .right)
  | .shiftL => plan (.count op.src.bits) (.overflow .mul .left (.scale 63))
  | .shiftR => plan (.count op.src.bits) (.shiftRight (op.src.bits - 1))
  | .div => plan (.divisor (if op.src.signed then some op.src.lower else none)) .quotient
  | .rem => plan (.divisor none) (.remainder op.src.signed)
  | _ => none

def Operand.render (a b : String) : Operand → String
  | .left => a | .right => b | .zero => "0"
  | .scale mask => s!"(UINT64_C(1) << {shiftCount mask b})"

def Builtin.name : Builtin → String
  | .add => "add" | .sub => "sub" | .mul => "mul"

def reject (refused : C.Statement) (test : String) : C.Statement :=
  "if (" ++ test ++ ") " ++ refused ++ " "

def Stage.render (s : Stage) (a b : String) (refused : C.Statement) : C.Statement :=
  let store := fun (expr : String) => C.Statement.text ("value = " ++ expr ++ "; ")
  match s with
  | .convert => reject refused s!"__builtin_add_overflow({a}, 0, &value)"
  | .overflow fn lhs rhs => reject refused s!"__builtin_{fn.name}_overflow({lhs.render a b}, {rhs.render a b}, &value)"
  | .shiftRight mask => store (Integer.shiftRight mask a b)
  | .quotient => store (Integer.quotient a b)
  | .remainder zeroOnNegOne => store (Integer.remainder zeroOnNegOne a b)

def Precheck.render (g : Precheck) (a b : String) (refused compute : C.Statement) : C.Statement :=
  match g with
  | .none => compute
  | .count limit => reject refused s!"(uint64_t){b} >= {limit}" ++ compute
  | .divisor min =>
    let check := match min with
      | Option.none => compute
      | some n => reject refused s!"{a} == {constant n} && {b} == -1" ++ compute
    reject refused (b ++ " == 0") ++ check

/-- Combine both bounds before a cast. After arithmetic, separate guards
    let the C compiler discharge each bound from the preceding operation. -/
def boundChecks (beforeCast : Bool) (either : α → α → α) (tests : List α) : List α :=
  match beforeCast, tests with
  | true, [lo,hi] => [either lo hi]
  | _, _ => tests

def refinements (d : IntDomain) (x : String) (refused : C.Statement) (beforeCast := false) : C.Statement :=
  let tests := boundChecks beforeCast (· ++ " || " ++ ·) (invalid d x)
  C.Statement.join "" (tests.map (reject refused))

/-- Commit to the destination only after all guards on the staged value.
    Refusal preserves it even when it aliases an operand. -/
def CheckedPlan.render (p : CheckedPlan) (x y dst : String) (refused : C.Statement) : C.Statement :=
  let a := cast p.src x
  let checked := if p.checksSource then
      refinements p.sourceDomain a refused true ++ C.Statement.text ("value = " ++ cast p.dst.rep a ++ "; ")
    else
      let b := cast p.rightRep y
      p.precheck.render a b refused (p.compute.render a b refused) ++ refinements p.dst "value" refused
  "{ " ++ p.dst.rep.ctype ++ " value; " ++ checked ++ dst ++ " = value; }"

end Vive.Core.Native.Integer
