-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Operands
import Vive.Core.TypeBindings

namespace Vive.Core.Check

def integerDomain (t : Ty) : Result IntDomain :=
  t.intDomain?.elim (.error s!"expected an integer, found {t.spelling}") .ok

def intLiteral? (s : String) : Result (Option Int) := do
  if s.startsWith "-" then return decimalInt? s
  return (← wordLiteral? s).map (Int.ofNat ·.toNat)

/-- Only a register operand can supply the representation for a cast
    or comparison. A literal keeps its spelling even when a programmatic
    slot happens to have that name. -/
def OperandScope.integerRegister? (scope : OperandScope) (text : String) : Option Nat := do
  let i ← (scope.index text).toOption
  guard (intLiteral? text).toOption.join.isNone
  return i

def widthAllowed (t : Ty) (op : IntFn) : Bool :=
  !(t matches .integer (.interval ..)) || (Requirements.IntegerLimit.bits? op).isNone

def integerTarget (scope : OperandScope) (op : IntFn) (i : Nat) : Result IntDomain := do
  if op.compares then
    expectTy (scope.slot i) .boolean
    return .word
  let ty := (scope.slot i).ty
  unless widthAllowed ty op do throw (Requirements.noWidth ty)
  integerDomain ty

def integerSource (scope : OperandScope) (op : IntFn) (target : Ty) (args : List String) : Result Ty := do
  if op.compares || op == .cast || op == .bits then
    let some i := args.findSome? scope.integerRegister? | throw "expected an integer slot"
    return (scope.slot i).ty
  return target

def integerOperand (scope : OperandScope) (source : Ty) (src : IntDomain) (assign : Bool) (text : String) : Result Arg := do
  if let some n ← intLiteral? text then
    unless (IntDomain.full src.rep).contains n && (!assign || src.contains n) do
      let allowed := if assign && !src.contains n then src else .full src.rep
      throw s!"'{text}' is outside {allowed.spelling}"
    return .lit (intWord n)
  return .reg (← scope.typed text source)

/-- Slot operands agree exactly. Literal operands have the selected integer
    representation. Only direct assignment must also satisfy its refinement. -/
def resolveInteger (scope : OperandScope) (op : IntFn) (out : String) (args : List String) : Result Op := do
  let i ← scope.index out
  let target := (scope.slot i).ty
  let dst ← integerTarget scope op i
  unless args.length == (if op.unary then 1 else 2) do throw "wrong integer operand count"
  let source ← integerSource scope op target args
  let src ← integerDomain source
  unless op.checked || op == .set || dst.unrestricted do
    throw "bit operations require an unrestricted integer result"
  let operands ← args.mapM (integerOperand scope source src (op == .set))
  return .scalar i (.integer ⟨op,src.rep,dst⟩ operands.head! (operands[1]?.getD (.lit 0)))

/-- Exact literals constrain the eventual carrier. Only register operands
    have a storage location to read in the polymorphic frame. -/
def openOperands (scope : OperandScope) (source : Ty) : List String → Result (List Nat × List Int)
  | [] => pure ([],[])
  | arg :: rest => do
    let (reads,literals) ← openOperands scope source rest
    if let some n ← intLiteral? arg then return (reads,n :: literals)
    return ((← scope.typed arg source) :: reads,literals)

/-- A place in the frame takes precedence over a type member. -/
def integerEndpoint? (s : OperandScope) (fn : IntFn) (t : Ty) (xs : List String) :=
  match fn,t,xs with
  | .set,.var param,[x] =>
    if Identifier.valid param true && (s.integerRegister? x).isNone then
      let path := x.splitOn "."
      if path == [param,"min"] then some false
      else if path == [param,"max"] then some true else none
    else none
  | _,_,_ => none

def openInputs (scope : OperandScope) (fn : IntFn) (t : Ty) (args : List String) :
    Result (List Nat × List IntLiteral) := do
  if let some upper := integerEndpoint? scope fn t args then return ([],[.endpoint upper])
  let (ids,ns) ← openOperands scope t args
  return (ids,ns.map .value)

def openIntegerTarget (op : IntFn) (dst : Slot) : Result Unit := do
  if op.compares then expectTy dst .boolean
  else unless dst.ty.admitsInteger do throw s!"expected an integer, found {dst.ty.spelling}"

def openIntegerTypes (dst src : Ty) := (dst matches .var _) || (src matches .var _)

/-- Specialization rechecks this instruction after substituting every slot
    type. No width or signedness is chosen for an open parameter. -/
def typedInteger (scope : OperandScope) (op : IntFn) (out : String) (args : List String) : Result Op := do
  if scope.decl.params.isEmpty then return ← resolveInteger scope op out args
  let i ← scope.index out
  let target := (scope.slot i).ty
  let source ← integerSource scope op target args
  unless openIntegerTypes target source do return ← resolveInteger scope op out args
  openIntegerTarget op (scope.slot i)
  unless source.admitsInteger do throw s!"expected an integer, found {source.spelling}"
  unless args.length == (if op.unary then 1 else 2) do throw "wrong integer operand count"
  let (reads,literals) ← openInputs scope op source args
  return .openScalar i (.integer op) reads literals

end Vive.Core.Check
