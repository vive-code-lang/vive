-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.StoredWord.Scalar
import Vive.Surface.IntegerOp
import Vive.Surface.Lowering.Numeric
import Vive.Surface.Lowering.Observe

namespace Vive.Surface.Lowering

/-- Signed order compares biased words. Both branches and selects observe
    the original operand order before the comparator swaps or reverses it. -/
def comparisonInputs (s : Site) (cmp : Comparison) (ty : Option Ty) (left right : Value) :
    Emit (String × String × Bool) := do
  unless left.kind == right.kind && (left.kind == .word || (left.kind == .boolean && (cmp.op matches .eq))) do
    problem s "S_TYPE" "comparison requires compatible scalar operands"
  if signed (ty.bind (← read).types.domain) && !(cmp.op matches .eq) then
    return (← biased s left.operand, ← biased s right.operand, true)
  return (left.operand, right.operand, false)

private def magnitude (s : Site) (x : String) : Emit (String × String) := do
  let sg ← slot
  let mag ← slot
  emit s ["sar",sg,x,"63","64"]
  emit s ["xor",mag,x,sg]
  emit s ["sub",mag,mag,sg]
  return (sg,mag)

private def signedArithmetic (s : Site) (op : IntegerOp) (x y : String) (width : Nat) : Emit Value := do
  let r ← slot
  match op with
  | .add | .sub =>
    let add := op == .add
    let a ← slot; let b ← slot
    emit s [op.wordOpcode,r,x,y]
    emit s ["xor",a,x,if add then r else y]
    emit s ["xor",b,if add then y else x,r]
    emit s ["and",a,a,b]
    emit s ["lt",a,toString (2^63),"else",← refusal s]
  | .mul =>
    let high ← slot; let sg ← slot; let correction ← slot
    emit s ["mul",r,x,y]; emit s ["mulhi",high,x,y]
    for (a,b) in [(x,y),(y,x)] do
      emit s ["sar",sg,a,"63","64"]; emit s ["and",correction,sg,b]
      emit s ["sub",high,high,correction]
    emit s ["sar",sg,r,"63","64"]; emit s ["eq",high,sg,"else",← refusal s]
  | .div | .rem =>
    let (sx,mx) ← magnitude s x
    let (sy,my) ← magnitude s y
    let q ← slot; let m ← slot
    emit s ["divmod",q,m,mx,my,"else",← refusal s]
    let quotient := op == .div
    let mut sg := sx
    if quotient then
      sg ← slot
      let bound ← slot
      emit s ["xor",sg,sx,sy]; emit s ["or",bound,sg,toString (2^63-1)]
      emit s ["le",q,bound,"else",← refusal s]
    emit s ["xor",r,if quotient then q else m,sg]
    emit s ["sub",r,r,sg]
  | .shiftL | .shiftR =>
    emit s ["le",y,toString (width-1),"else",← refusal s]
    if op == .shiftR then emit s ["sar",r,x,y,"64"]
    else
      let recovered ← slot
      emit s ["shl",r,x,y]; emit s ["sar",recovered,r,y,"64"]
      emit s ["eq",recovered,x,"else",← refusal s]
  | .band | .xor | .bor => emit s [op.wordOpcode,r,x,y]
  | _ => problem s "S_TYPE" "invalid signed arithmetic operation"
  return {operand := r}

/-- The word ABI transports a signed result sign-extended. A zero-count
    arithmetic shift at the declared width performs that extension. -/
private def fixedWrap (s : Site) (op : IntegerOp) (rep : Core.IntRep)
    (left right : Value) : Emit Value := do
  let r ← slot
  let w := rep.bits
  if op == .wrapShiftR && rep.signed then
    emit s ["sar",r,left.operand,right.operand,toString w]
    return {operand := r}
  let mask := (wordMask (some rep)).toNat
  let mut x := left.operand
  let mut y := right.operand
  if (op matches .wrapShiftL | .wrapShiftR) && w < 64 then
    y ← slot
    emit s ["and",y,right.operand,toString (w-1)]
  if op == .wrapShiftR && w < 64 then
    x ← slot
    emit s ["and",x,left.operand,toString mask]
  emit s [op.wordOpcode,r,x,y]
  -- A distinct destination lets bit demand narrow the arithmetic itself.
  let mut result := r
  if w < 64 && op != .wrapShiftR then
    result ← slot
    if rep.signed then emit s ["sar",result,r,"0",toString w]
    else emit s ["and",result,r,toString mask]
  return {operand := result, upper := mask}

/-- Only physical snapshots and unassigned bindings may name reusable definitions.
    A mutable source variable must never inherit a fact about its previous contents. -/
private def stableOperand (operand : String) : Emit Bool := do
  return !(← get).mutableHomes.contains operand

def unsignedArithmetic (s : Site) (op : IntegerOp) (left right : Value) : Emit Value := do
  let x := left.operand
  let y := right.operand
  discard <| typed s left .word; discard <| typed s right .word
  let r ← slot
  if op matches .div | .rem then
    let unused ← slot
    let (q,m) := if op == .div then (r,unused) else (unused,r)
    emit s [op.wordOpcode,q,m,x,y,"else",← refusal s]
    if op == .div && (← stableOperand y) then
      let cap := ⟨left.upper,(← get).differences[x]?⟩
      modify fun b => {b with quotients := b.quotients.insert r ⟨y,cap⟩}
    return {operand := r, upper := if op == .rem then min left.upper (right.upper-1) else left.upper}
  if op == .sub then
    if right.upper > left.lower && !(← get).bounds.ordered.contains (y,x) then emit s ["le",y,x,"else",← refusal s]
    if ← stableOperand y then modify fun b => {b with differences := b.differences.insert r (y,left.upper)}
  if op matches .shiftL | .shiftR then
    if right.upper ≥ 64 then emit s ["le",y,"63","else",← refusal s]
    if op == .shiftL && left.upper > limit >>> min right.upper 63 then
      let bound ← slot
      emit s ["shr",bound,toString limit,y]
      emit s ["le",x,bound,"else",← refusal s]
  emit s [op.wordOpcode,r,x,y]
  let bounds := (← get).bounds
  let cap := if op matches .mul | .wrapMul then bounds.capacity? x y else none
  if let some known := cap then modify fun b => {b with products := b.products.insert r known}
  if op == .add && left.upper+right.upper > limit then
    let products := (← get).products
    let fits := fun prod base => (products[prod]?.bind (·.base)).any (·.1 == base)
    unless fits x y || fits y x do emit s ["le",x,r,"else",← refusal s]
  if op == .mul && left.upper*right.upper > limit && cap.isNone then
    let top ← slot
    emit s ["mulhi",top,x,y]; emit s ["eq",top,"0","else",← refusal s]
  let bound := fun f => Core.StoredWord.binaryUpper f none none left.upper right.upper
  let upper := match op with
    | .band => bound .band
    | .bor => bound .bor
    | .xor => bound .xor
    | .shiftR | .wrapShiftR => left.upper >>> (right.literal.getD 0 % 64)
    | .shiftL | .wrapShiftL => min limit (left.upper <<< min right.upper 63)
    | .add | .wrapAdd => bound .add
    | .mul | .wrapMul => min (cap.map (·.available) |>.getD limit) (left.upper*right.upper)
    | .sub => left.upper
    | _ => limit
  return {operand := r, upper}

def selectComparison (t : Token) (cmp : Comparison) (leftTy : Option Ty) (left right : Value) : Emit Value := do
  let s := t.toSite
  let (x,y,_) ← comparisonInputs s cmp leftTy left right
  let r ← slot
  let (op,a,b) := cmp.operands x y
  if (← get).observed.isSome then Observe.predicate t.text x y (.select r 1 0)
  emit s ["select."++op,r,a,b,if cmp.reversed then "0" else "1",if cmp.reversed then "1" else "0"]
  return {operand := r, kind := .boolean, upper := 1}

private def integerValue (t : Token) (op : IntegerOp) (rep : Core.IntRep) (left right : Value) : Emit Value := do
  let s := t.toSite
  let width := rep.bits
  if op.wraps && (rep.signed || width < 64) then return ← fixedWrap s op rep left right
  if rep.signed then
    return ← signedArithmetic s op left.operand right.operand width
  -- The narrow count check belongs to the data representation. The
  -- observed word operation takes the resulting bounded count.
  let mut rhs := right
  if (op matches .shiftL | .shiftR) && width < 64 && right.upper ≥ width then
    emit s ["le",right.operand,toString (width-1),"else",← refusal s]
    rhs := {right with upper := width-1}
  Observe.operator t left rhs (unsignedArithmetic s op left rhs)

/-- The data type selects both the operation and its result bounds.
    Resolve it once even when the shift count has a different type. -/
def loweredArithmetic (t : Token) (ty : Option Ty) (left right : Value) : Emit Value := do
  let some op := IntegerOp.parse? t.text | problem t.toSite "S_TYPE" "expected an integer operator"
  let dom := ty.bind (← read).types.domain
  let raw ← integerValue t op ((dom.map NumericDomain.rep).getD Core.IntDomain.word.rep) left right
  guardDomain t.toSite dom raw

end Vive.Surface.Lowering
