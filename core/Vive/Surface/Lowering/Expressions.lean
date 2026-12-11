-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lanes
import Vive.Surface.Lowering.Arithmetic
import Vive.Surface.Export.Span
import Vive.Surface.Ownership.Lower
import Vive.Surface.Provider.Emit
import Vive.Surface.Lowering.Views

namespace Vive.Surface.Lowering.Expressions

/-- Masking cannot invalidate the count when its domain contains all six-bit
    values or when every member already fits in six bits. -/
private def fitsMaskedCount (d : NumericDomain) : Bool :=
  (d.lower ≤ 0 && 63 ≤ d.upper) || (0 ≤ d.lower && d.upper ≤ 63)

private def literalValue (s : Site) (n : Nat) : Emit Value := do
  if n > limit then problem s "S_CONSTANT" "literal exceeds the unsigned word range"
  return constant n

private def constrain (s : Site) (ty : Option Ty) (v : Value) : Emit Value := do
  if let some t := ty then guardResult s t v else pure v

/-- Scalar joins retain range-aware guards. Compound joins guard the selected
    fields and canonical inactive padding before any result lane is written. -/
private def guardMatchResult (s : Site) (ty : Ty) (v : Value) : Emit Value := do
  let types := (← read).types
  if types.isScalar ty then return ← guardResult s ty v
  unless Ownership.copyableMatchResult types ty && v.operands.size == types.width ty do
    problem s "S_TYPE" "match result requires a closed copyable word vector"
  Aggregate.guardValue guardScalar s ty v.operands
  return v

private def residentFieldValue? (base : Expr) (field : Token) : Emit (Option Value) := do
  let c ← read
  let some baseTy ← typeOf? base | return none
  unless c.types.residents[baseTy.spelling]?.any (·.kind == .word) && field.text == "value" do return none
  let .name token := base | problem field.toSite "S_RESOURCE" "resident projection requires its exact lexical binding"
  let some fn := c.fn | problem field.toSite "S_RESOURCE" "resident projection requires checked ownership"
  let some origin := fn.origins[token.toSite.key]? | problem field.toSite "S_RESOURCE" "resident binding lacks an origin"
  unless fn.residentSites.toList.any (fun (_,fact) =>
      fact.binder == origin.toSite.key && fact.role == baseTy.spelling) do
    problem field.toSite "S_RESOURCE" "resident projection lacks its lexical ownership certificate"
  let binding ← findVar token
  let result ← slot
  emit field.toSite ["ref.word",result,binding.name]
  return some {operand := result}

private def projection (eval : Expr → Emit Value) (e : Expr) : Emit Value := do
  let c ← read
  if c.hasHosts then
    if let some v ← hostValue? eval e then return v
  if let .field base field := e then
    if let some v ← residentFieldValue? base field then return v
    if c.hasOwners then
      if let some v ← Ownership.metadataField? eval base field then return v
    if let some v ← Aggregate.fieldValue? eval base field then return v
  let some v ← viewRead? eval e | problem e.site "S_TYPE" "expected a field or view element"
  return v

private def invokeProcedure (value : Expr → Emit Value) (n : Token) (callee : String)
    (args : Array Expr) (dest : Option (Array String)) : Emit Value := do
  let c ← read
  let some layout := c.links[callee]? | problem n.toSite "S_CALL" s!"no physical signature for {callee}"
  let params := c.types.signatures.get! callee
  let mut actuals := #[]
  let mut windows := #[]
  for ((_,t),arg) in params.params.zip args do
    let k := kindOf c.types t
    if k.isWordValue then
      let v ← value arg
      for operand in v.operands do
        let actual ← slot; emit arg.site ["set",actual,operand]; actuals := actuals.push actual
    else if k == .place then
      actuals := actuals.push (← value arg).operand
    else
      let root := match arg with | .window root .. => root | _ => arg
      let .name name := root | problem arg.site "S_VIEW" "view arguments must name an incoming root"
      let v ← incomingView name
      unless v.kind == k || (v.kind == .mutableBytes && k == .bytes) do
        problem arg.site "S_VIEW" "argument requires the declared view capability"
      if let .window _ site first stop := arg then
        let low ← typed first.site (← value first) .word
        let high ← typed stop.site (← Observe.hold low (value stop)) .word
        let count ← windowCount site (k == .words) v.name low.operand high.operand
        if k == .words then
          windows := windows.push (actuals.size,low.operand,count)
          actuals := actuals.push v.name
        else actuals := actuals.push s!"{v.name}[{low.operand},{count}]"
      else actuals := actuals.push v.name
  let resultTy := params.result
  unless windows.isEmpty do
    if layout.exits.isSome then
      let mut borrows := #[]
      for (index,first,count) in windows do
        let child ← localSlot "?:span"
        borrows := borrows.push ⟨"span.open",child,actuals[index]!,first,count⟩
        actuals := actuals.set! index child
      openWindows n.toSite borrows
      return ← Lowering.invoke n.toSite layout actuals resultTy dest (borrows.map (·.child))
    return ← Export.Span.invoke n.toSite layout actuals windows resultTy dest
  return ← Lowering.invoke n.toSite layout actuals resultTy dest

mutual
  partial def value (e : Expr) : Emit Value := valueInto e none

  partial def valueInto (e : Expr) (dest : Option (Array String)) : Emit Value := do
    let c ← read
    -- Leaves carry their value in the syntax or its local binding. Only composed
    -- expressions need a checked result, constant fold or call resolution.
    let info := match e with
      | .literal .. | .boolean .. | .name .. => none
      | _ => c.fn.bind fun f => f.exprs[e.site.key]?
    let ty := info.map (·.type)
    if let some n := info.bind (·.constant) then
      return constant ((n % (2^64 : Int)).toNat) (if ty == some (.named "Bool") then .boolean else .word)
    match e with
    | .call n args =>
      if let some i := info then
        if c.hasOwners then
          if let some v ← Ownership.emitCall? value n args i then return v
        if let some plan := c.providers[n.text]? then
          if let some v ← providerCall? value n args plan i.type then return v
        match i.call with
        | some .lanes =>
          let operands ← args.mapM value
          let r ← slot
          emit n.toSite (Lanes.spelling n :: r :: operands.toList.map (·.operand))
          return {operand := r}
        | some (.record t) => return ← Aggregate.recordValue value t args
        | some (.alternative t tag) => return ← Aggregate.alternativeValue value t tag args
        | some .convert =>
          let arg := args[0]!
          if let some v ← viewRead? value arg then
            return ← convertWord arg.site .rawWord i.type v
          let v ← typed arg.site (← value arg) .word
          return ← convertWord n.toSite ((← typeOf? arg).getD .rawWord) i.type v
        | some (.procedure name) => return ← invokeProcedure value n name args dest
        | none => pure ()
      invokeProcedure value n n.text args dest
    | .field .. | .index .. =>
      let v ← projection value e
      if let some target := info.bind ExprInfo.conversion? then
        return ← convertWord e.site .rawWord target v
      return v
    | .propagate tok arg =>
      if c.hasOwners then
        if let some v ← Ownership.propagate? value publish tok arg then return v
      if let some v ← Aggregate.propagate? value publish tok arg then return v
      problem e.site "S_CONTROL" "expression requires its enclosing outcome or task scope"
    | .literal t n => literalValue t.toSite n
    | .boolean _ b => return constant (if b then 1 else 0) .boolean
    | .name t | .awaitTask _ (.name t) =>
      let v ← findVar t
      let range := (← get).bounds.ranges.getD v.name {}
      return {operand := v.name, kind := v.kind, tail := v.tail, upper := min range.upper (if v.kind == .boolean then 1 else v.upper), lower := range.lower}
    | .matchValue keyword scrutinee arms =>
      let some resultTy := ty | problem keyword.toSite "S_TYPE" "missing checked match result"
      Aggregate.matchValue value guardMatchResult (condition · · ·) keyword scrutinee arms resultTy
    | .unary op a =>
      if op.text == "~" then
        let mask := c.types.complementMask (ty.getD .rawWord)
        return ← loweredArithmetic {op with text := "^"} ty (← value a) (constant mask.toNat)
      if op.text == "-" && signed (ty.bind c.types.domain) then
        let arg ← value a
        let valid ← fresh
        emit op.toSite ["eq",arg.operand,toString (2^63),"->",← refusal,valid]; mark op.toSite valid
        let r ← slot; emit op.toSite ["sub",r,"0",arg.operand]
        return ← constrain op.toSite ty {operand := r}
      if op.text == "-" && (a matches .literal _ 0) then return constant 0
      if op.text != "!" then problem op.toSite "S_UNSUPPORTED" "negation requires a signed domain"
      let x ← typed op.toSite (← value a) .boolean
      if let some n := x.literal then return constant (1-n) .boolean
      let r ← slot; emit op.toSite ["xor",r,x.operand,"1"]; return {operand := r, kind := .boolean, upper := 1}
    | .binary op a b =>
      if c.hasHosts then
        if let some v ← hostValue? value e then return v
      if op.text == "&&" || op.text == "||" then
        let r ← slot; let yes ← fresh; let no ← fresh; let done_ ← fresh
        discard <| condition e yes no
        mark op.toSite yes; emit op.toSite ["set",r,"1"]; jump op.toSite done_
        mark op.toSite no; emit op.toSite ["set",r,"0"]; mark op.toSite done_
        return {operand := r, kind := .boolean, upper := 1}
      let left ← value a
      -- Core shifts already reduce their count modulo the word width. Preserve the Surface
      -- range for guarding overflow, and feed the shift its original count.
      if let .binary mask base (.literal _ 63) := b then
        if let some shift := IntegerOp.shift? op.text then
          if mask.text == "&" && !shift.wraps &&
              (ty.bind c.types.integerRep?).any (fun rep => !rep.signed && rep.width == .u64) &&
              ((← typeOf? b).bind c.types.domain).any fitsMaskedCount then
            let count ← typed mask.toSite (← Observe.hold left (value base)) .word
            let reduced := if let some n := count.literal then constant (n % 64) else {count with upper := min 63 count.upper}
            return ← constrain op.toSite ty (← unsignedArithmetic op.toSite shift left reduced)
      let right ← Observe.hold left (value b)
      if let some cmp := comparison? op.text then
        let raw ← selectComparison op cmp (← typeOf? a) left right
        return ← constrain op.toSite ty raw
      loweredArithmetic op ty left right
    | .window .. => problem e.site "S_VIEW" "windows are call-local view arguments"
    | .awaitTask .. | .spawn .. => problem e.site "S_CONTROL" "expression requires its enclosing outcome or task scope"

  partial def condition (e : Expr) (yes no : String)
      (parent : Option (Frame.BooleanContext String) := none) : Emit (Bounds × Bounds) := do
    let route := if (← get).observed.isSome then some (parent.getD (.result yes no)) else none
    let before := (← get).bounds
    match e with
    | .unary op arg => if op.text == "!" then return (← condition arg no yes (route.map .negate)).swap
    | .binary op a b =>
      if op.text == "&&" || op.text == "||" then
        let next ← fresh
        let both := op.text == "&&"
        let first := route.map (fun r => if both then .both next r else .either next r)
        let (ay,an) ← condition a (if both then next else yes) (if both then no else next) first
        mark op.toSite next
        modify fun b => {b with bounds := if both then ay else an}
        let (byes,bno) ← condition b yes no route
        modify fun b => {b with bounds := before}
        return if both then (byes,before) else (before,bno)
      if let some cmp := comparison? op.text then
        let lhsType ← typeOf? a
        if lhsType == some .text then
          let predicate ← value e
          Observe.test route "==" predicate.operand "1"
          emit op.toSite ["eq",predicate.operand,"1","->",yes,no]
          return (before,before)
        let x ← value a; let y ← Observe.hold x (value b)
        let (lx,ry,signedCompare) ← comparisonInputs op.toSite cmp lhsType x y
        let (test,l,r) := cmp.operands lx ry
        let inv := cmp.reversed
        Observe.test route op.text lx ry
        emit op.toSite [test,l,r,"->",if inv then no else yes,if inv then yes else no]
        if signedCompare then return (before,before)
        let assigned := (← read).assigned
        let stable := fun e (v : Value) => match e with
          | Expr.name t => if assigned.contains t.text then none else some v.operand
          | _ => none
        let sx := stable a x
        let sy := stable b y
        let state ← get
        let edge := fun truth => Id.run do
          let relation := cmp.relation truth
          let bounds := before.edge relation sx sy ⟨x.lower,x.upper⟩ ⟨y.lower,y.upper⟩
          let attach := fun (b : Bounds) (count divisor : String) =>
            (state.quotients[divisor]?).elim b fun q => b.withCapacity count q.divisor q.capacity (state.mutableHomes.contains count)
          let bounds := if relation.impliesLE then attach bounds x.operand y.operand else bounds
          return if relation.flip.impliesLE then attach bounds y.operand x.operand else bounds
        return (edge true,edge false)
    | _ => pure ()
    let x ← typed e.site (← value e) .boolean
    Observe.test route "==" x.operand "1"
    emit e.site ["eq",x.operand,"1","->",yes,no]
    return (before,before)
end

end Vive.Surface.Lowering.Expressions
