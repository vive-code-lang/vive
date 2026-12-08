-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Targets
import Vive.Surface.Concurrency.Dispatch
import Vive.Surface.Lanes
import Vive.Surface.Lowering.Numeric
import Vive.Surface.Lowering.Observe
import Vive.Surface.Export.Span
import Vive.Surface.Ownership.Lower
import Vive.Surface.Provider.Emit
import Vive.Surface.Control
import Vive.Core.ByteLayout

namespace Vive.Surface
open Vive.Source (Line)
open Lowering

private def opName : String → String
  | "+" | "+%" => "add" | "-" | "-%" => "sub" | "*" | "*%" => "mul"
  | "&" => "and" | "|" => "or" | "^" => "xor" | "<<" => "shl" | _ => "shr"

/-- Only physical snapshots and unassigned bindings may name reusable definitions.
    A mutable source variable must never inherit a fact about its previous contents. -/
private def stableOperand (operand : String) : Emit Bool := do
  return !(← get).mutableHomes.contains operand

private def forwardFacts (dest source : String) : Emit Unit := do
  let b ← get
  if let some v := b.differences[source]? then modify fun a => {a with differences := a.differences.insert dest v}
  if let some v := b.quotients[source]? then modify fun a => {a with quotients := a.quotients.insert dest v}
  if let some v := b.products[source]? then modify fun a => {a with products := a.products.insert dest v}

private def arithmetic (t : Token) (left right : Value) : Emit Value := do
  let s := t.toSite
  let x := left.operand
  let y := right.operand
  if let some cmp := comparison? t.text then
    unless left.kind == right.kind && (left.kind == .word || (left.kind == .boolean && (cmp.op matches .eq))) do
      problem s "S_TYPE" "comparison requires compatible scalar operands"
    let r ← slot
    let (op,a,b) := cmp.operands x y
    let inv := cmp.reversed
    if (← get).observed.isSome then Observe.predicate t.text x y (.select r 1 0)
    emit s ["select."++op,r,a,b,if inv then "0" else "1",if inv then "1" else "0"]
    return {operand := r, kind := .boolean, upper := 1}
  discard <| typed s left .word; discard <| typed s right .word
  let r ← slot
  if t.text == "/" || t.text == "%" then
    let unused ← slot
    let (q,m) := if t.text == "/" then (r,unused) else (unused,r)
    emit s ["divmod",q,m,x,y,"else",← refusal]
    if t.text == "/" && (← stableOperand y) then
      let cap := ⟨left.upper,(← get).differences[x]?⟩
      modify fun b => {b with quotients := b.quotients.insert r ⟨y,cap⟩}
    return {operand := r, upper := if t.text == "%" then min left.upper (right.upper-1) else left.upper}
  if t.text == "-" then
    if right.upper > left.lower && !(← get).bounds.ordered.contains (y,x) then emit s ["le",y,x,"else",← refusal]
    if ← stableOperand y then modify fun b => {b with differences := b.differences.insert r (y,left.upper)}
  if t.text == "<<" || t.text == ">>" then
    if right.upper ≥ 64 then emit s ["le",y,"63","else",← refusal]
    if t.text == "<<" && left.upper > limit >>> min right.upper 63 then
      let bound ← slot
      emit s ["shr",bound,toString limit,y]
      emit s ["le",x,bound,"else",← refusal]
  emit s [opName t.text,r,x,y]
  let b ← get
  let cap := if t.text == "*" || t.text == "*%" then b.bounds.capacity? x y else none
  if let some known := cap then modify fun b => {b with products := b.products.insert r known}
  let fitsSum := fun prod base => (b.products[prod]?.bind (·.base)).any (·.1 == base)
  if t.text == "+" && left.upper+right.upper > limit && !fitsSum x y && !fitsSum y x then emit s ["le",x,r,"else",← refusal]
  if t.text == "*" && left.upper*right.upper > limit && cap.isNone then
    let top ← slot
    emit s ["mulhi",top,x,y]; emit s ["eq",top,"0","else",← refusal]
  let upper := match t.text with
    | "&" => min left.upper right.upper
    | ">>" => left.upper >>> right.literal.getD 0
    | "<<" => min limit (left.upper <<< min right.upper 63)
    | "+" | "+%" => min limit (left.upper+right.upper)
    | "*" | "*%" => min (cap.map (·.available) |>.getD limit) (left.upper*right.upper)
    | "-" => left.upper
    | _ => limit
  return {operand := r, upper}

private def literalValue (s : Site) (n : Nat) : Emit Value := do
  if n > limit then problem s "S_CONSTANT" "literal exceeds the unsigned word range"
  return constant n

private def smallLayout (t : Token) : Emit (String × Nat) := do
  let .ok layout := Core.ByteLayout.parse t.text | problem t.toSite "S_TYPE" "unknown packed byte layout"
  if layout == .u8 then problem t.toSite "S_TYPE" "single bytes use an unqualified index"
  return (t.text,layout.bytes)

private def view (t : Token) : Emit Binding := do
  let v ← findVar t
  unless [.bytes,.mutableBytes,.words].contains v.kind do problem t.toSite "S_VIEW" "this read requires an incoming view"
  return v

private def loweredArithmetic (op : Token) (leftTy : Option Ty) (a b : Value) : Emit Value := do
  let env := (← read).types
  if signed (leftTy.bind env.domain) then
    if let some c := comparison? op.text then
      if c.op matches .eq then return ← arithmetic op a b
      return ← arithmetic op {operand := ← biased op.toSite a.operand} {operand := ← biased op.toSite b.operand}
    return ← signedArithmetic op a.operand b.operand
  Observe.operator op a b (arithmetic op a b)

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
  let c <- read
  let residentBaseType <- typeOf? base
  let some baseTy := residentBaseType | return none
  unless c.types.residents[baseTy.spelling]?.any (·.kind == .word) && field.text == "value" do return none
  let .name token := base | problem field.toSite "S_RESOURCE" "resident projection requires its exact lexical binding"
  let some fn := c.fn | problem field.toSite "S_RESOURCE" "resident projection requires checked ownership"
  let some origin := fn.origins[token.toSite.key]? | problem field.toSite "S_RESOURCE" "resident binding lacks an origin"
  unless fn.residentSites.toList.any (fun (_,fact) =>
      fact.binder == origin.toSite.key && fact.role == baseTy.spelling) do
    problem field.toSite "S_RESOURCE" "resident projection lacks its lexical ownership certificate"
  let binding <- findVar token
  let result <- slot
  emit field.toSite ["ref.word",result,binding.name]
  return some {operand := result}

mutual
  private partial def value (e : Expr) : Emit Value := valueInto e none

  private partial def valueInto (e : Expr) (dest : Option (Array String)) : Emit Value := do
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
        | _ => pure ()
    | .field .. | .index .. | .binary .. =>
      if c.hasHosts then
        if let some v ← hostValue? value e then return v
      if let .field base field := e then
        let residentField <- residentFieldValue? base field
        if let some v := residentField then return v
        if c.hasOwners then
          if let some v ← Ownership.metadataField? value base field then return v
        let aggregateField <- Aggregate.fieldValue? value base field
        if let some v := aggregateField then return v
    | .propagate tok arg =>
      if c.hasOwners then
        if let some v ← Ownership.propagate? value publish tok arg then return v
      if let some v ← Aggregate.propagate? value publish tok arg then return v
    | _ => pure ()
    match e with
    | .literal t n => literalValue t.toSite n
    | .boolean _ b => return constant (if b then 1 else 0) .boolean
    | .name t | .awaitTask _ (.name t) =>
      let v ← findVar t
      let range := (← get).bounds.ranges.getD v.name {}
      return {operand := v.name, kind := v.kind, tail := v.tail, upper := min range.upper (if v.kind == .boolean then 1 else v.upper), lower := range.lower}
    | .matchValue keyword scrutinee arms =>
      let some resultTy := ty | problem keyword.toSite "S_TYPE" "missing checked match result"
      Aggregate.matchValue value guardMatchResult keyword scrutinee arms resultTy
    | .unary op a =>
      if op.text == "~" then
        let bits ← loweredArithmetic {op with text := "^"} ty (← value a) (constant limit)
        return ← constrain op.toSite ty bits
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
      if op.text == "&&" || op.text == "||" then
        let r ← slot; let yes ← fresh; let no ← fresh; let done_ ← fresh
        discard <| condition e yes no
        mark op.toSite yes; emit op.toSite ["set",r,"1"]; jump op.toSite done_
        mark op.toSite no; emit op.toSite ["set",r,"0"]; mark op.toSite done_
        return {operand := r, kind := .boolean, upper := 1}
      let left ← value a
      -- Core shifts already reduce their count modulo the word width. Preserve the Surface
      -- range for guarding overflow, and feed the shift its original count.
      if (op.text == "<<" || op.text == ">>") && !signed (ty.bind c.types.domain) then
        if let .binary mask base (.literal _ 63) := b then
          if mask.text == "&" then
            let count ← typed mask.toSite (← Observe.hold left (value base)) .word
            let reduced := if let some n := count.literal then constant (n % 64) else {count with upper := min 63 count.upper}
            return ← constrain op.toSite ty (← arithmetic op left reduced)
      let operandTy ← if (comparison? op.text).isSome then typeOf? a else pure ty
      let raw ← loweredArithmetic op operandTy left (← Observe.hold left (value b))
      constrain op.toSite ty raw
    | .call n args =>
      let target := info.bind (·.call)
      let conversion := target.any (fun t => t matches .convert _)
      if conversion then
        unless args.size == 1 do problem n.toSite "S_ARITY" "Word requires one operand"
        let arg := args[0]!
        let converted := fun (site : Site) (v : Value) => do
          let fromType ← typeOf? arg
          if v.upper ≥ 2^63 && signed (fromType.bind c.types.domain) != signed (ty.bind c.types.domain) then
            emit site ["le",v.operand,toString (2^63-1),"else",← refusal]
          constrain site ty v
        let asNumber : Emit Value := do
          converted n.toSite (← typed arg.site (← value arg) .word)
        match arg with
        | .index root s idx =>
          if let some t ← typeOf? root then
            unless t matches .view _ do return ← asNumber
          let (base,layout,width) ← match root with
            | .name t => do let v ← view t; pure (v,none,if v.kind == .words then 8 else 1)
            | .field (.name t) field => do
              let v ← view t
              unless v.kind == .bytes || v.kind == .mutableBytes do problem s "S_TYPE" "packed loads require Bytes"
              let (l,w) ← smallLayout field; pure (v,some l,w)
            | _ => problem s "S_VIEW" "expected an incoming view"
          let i ← typed s (← value idx) .word
          let r ← slot
          let op := if base.kind == .words then "span.load" else if layout.isSome then "bytes.read" else "bytes.load"
          emit s ([op,r,base.name,i.operand] ++ layout.toList ++ ["else",← refusal])
          return ← converted s {operand := r, upper := 2^(8*width)-1}
        | .field (.name t) field =>
          let v ← findVar t
          unless [.bytes,.mutableBytes,.words].contains v.kind do return ← asNumber
          unless field.text == "len" do problem field.toSite "S_TYPE" "expected len"
          let r ← slot; emit field.toSite [if v.kind == .words then "span.len" else "bytes.len",r,v.name]
          return ← converted field.toSite {operand := r}
        | _ => asNumber
      else
        let callee := match target with | some (.procedure name) => name | _ => n.text
        let some layout := c.links[callee]? | problem n.toSite "S_CALL" s!"no physical signature for {callee}"
        let params := c.types.signatures.get! callee
        let mut actuals := #[]
        let mut windows := #[]
        for ((_,t),arg) in params.params.zip args do
          let k := kindOf c.types t
          if k == .word || k == .boolean || k == .composite then
            let v ← value arg
            for operand in v.operands do
              let actual ← slot; emit arg.site ["set",actual,operand]; actuals := actuals.push actual
          else if k == .place then
            actuals := actuals.push (← value arg).operand
          else
            let root := match arg with | .window root .. => root | _ => arg
            let .name name := root | problem arg.site "S_VIEW" "view arguments must name an incoming root"
            let v ← view name
            unless v.kind == k || (v.kind == .mutableBytes && k == .bytes) do
              problem arg.site "S_VIEW" "argument requires the declared view capability"
            if let .window _ site first stop := arg then
              let low ← typed first.site (← value first) .word
              let high ← typed stop.site (← Observe.hold low (value stop)) .word
              let extent ← slot; let count ← slot
              emit site ["le",low.operand,high.operand,"else",← refusal]
              emit site [if k == .words then "span.len" else "bytes.len",extent,v.name]
              emit site ["le",high.operand,extent,"else",← refusal]
              emit site ["sub",count,high.operand,low.operand]
              if k == .words then
                windows := windows.push (actuals.size,low.operand,count)
                actuals := actuals.push v.name
              else actuals := actuals.push s!"{v.name}[{low.operand},{count}]"
            else actuals := actuals.push v.name
        let resultTy := ty.getD (.named "Word")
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
    | .field .. | .index .. | .window .. =>
      problem e.site "S_TYPE" "a view projection requires an explicit result domain"
    | .propagate .. | .awaitTask .. | .spawn .. => problem e.site "S_CONTROL" "expression requires its enclosing outcome or task scope"

  private partial def condition (e : Expr) (yes no : String)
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
        unless x.kind == y.kind && (x.kind == .word || (x.kind == .boolean && ["==","!="].contains op.text)) do
          problem op.toSite "S_TYPE" "comparison requires compatible scalar operands"
        let signedCompare := signed (lhsType.bind (← read).types.domain) && !(cmp.op matches .eq)
        let lx ← if signedCompare then biased op.toSite x.operand else pure x.operand
        let ry ← if signedCompare then biased op.toSite y.operand else pure y.operand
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

private def assignTo (s : Site) (place : String) (v : Value) : Emit Unit := do
  if place != v.operand then emit s ["set",place,v.operand]

private partial def statements (xs : Array Stmt) : Emit Bool := do
  let mut falls := true
  for st in xs do
    unless falls do problem st.site "S_UNSUPPORTED" "unreachable statement"
    if (← get).observed.isSome then
      modify fun b => {b with observed := b.observed.map fun o => {o with starts := o.starts.push (st.site.key,b.lines.size)}}
    if (← read).hasOwners then
      if let some alive ← Ownership.emitStatement? value statements publish st then
        falls := alive
        continue
    match st with
    | .assignField .. | .unpack .. | .patternBind .. | .matchValue .. =>
      let some alive ← Aggregate.statement? value statements st | problem st.site "S_UNSUPPORTED" "statement requires a declared aggregate, owner, provider or task"
      falls := alive
    | .capture name expr => hostCapture value name expr
    | .taskScope group block =>
      falls ← Concurrency.concurrencyStatement value statements group block
    | .ret s none => jump s (← refusal); falls := false
    | .ret s (some expr) =>
      let dest ← match expr with
        | .call n _ => returnPlaces? n
        | _ => pure none
      publish s (← valueInto expr dest)
      falls := false
    | .bind t _ e =>
      let v ← value e
      bindResult t v
      unless (← read).assigned.contains t.text do forwardFacts (← findVar t).name v.operand
    | .assign t e =>
      let prior ← findVar t
      if prior.immutable then problem t.toSite "S_CONTROL" "count iteration indices cannot be assigned"
      let v ← typed t.toSite (← value e) prior.kind
      Aggregate.assignWords t.toSite prior.operands v.operands
      modify fun b => {b with bounds := b.bounds.afterWrite}
    | .store t idx rhs =>
      let root ← findVar t
      unless root.kind == .mutableBytes do problem t.toSite "S_VIEW" "byte store requires an edit root"
      let i ← typed idx.site (← value idx) .word
      let v ← typed rhs.site (← Observe.hold i (value rhs)) .word
      if let some n := v.literal then
        if n > 255 then problem rhs.site "S_CONSTANT" "byte literal must be within 0..255"
      emit t.toSite ["bytes.store",root.name,i.operand,v.operand,"else",← refusal]
    | .transfer t =>
      let some (stop,next) := (← read).loops | problem t.toSite "S_CONTROL" s!"{t.text} outside a loop"
      jump t.toSite (if t.text == "break" then stop else next); falls := false
    | .branch cond yes no =>
      if let #[.ret _ none] := yes then
        let good ← fresh
        let (_,onNext) ← condition cond (← refusal) good
        mark cond.site good; modify fun b => {b with bounds := onNext}
        falls ← withScope (statements no)
        continue
      let y ← fresh; let n ← fresh
      let before := (← get).bounds
      let (good,bad) ← condition cond y n
      mark cond.site y; modify fun b => {b with bounds := good}
      let initial := (← get).toCleanup
      let fy ← withScope (statements yes)
      let afterYes := (← get).bounds
      if no.isEmpty then
        mark cond.site n; modify fun b => {b with bounds := if fy then before.afterWrite else bad}
      else
        let join_ ← fresh
        if fy then jump cond.site join_
        let yesCleanup := (← get).toCleanup
        mark cond.site n; modify fun b => {b with bounds := bad,toCleanup := initial}
        let fn_ ← withScope (statements no)
        falls := fy || fn_
        if fy then
          mark cond.site join_
          modify fun b => {b with toCleanup := yesCleanup}
        modify fun b => {b with bounds := if fy && fn_ then before.afterWrite else if fy then afterYes else b.bounds}
    | .loop cond body =>
      let test ← fresh; let execute ← fresh; let stop ← fresh
      let before := (← get).bounds.afterWrite
      modify fun b => {b with bounds := before}
      mark cond.site test; let (entered,_) ← condition cond execute stop
      mark cond.site execute; modify fun b => {b with bounds := entered}
      let alive ← withReader (fun c => {c with loops := some (stop,test)}) (withScope (statements body))
      if alive then jump cond.site test
      mark cond.site stop; modify fun b => {b with bounds := before}
    | .count t endpoint body =>
      let s := t.toSite
      let v ← typed endpoint.site (← value endpoint) .word
      let bound ← slot; assignTo s bound v
      let i ← slot; emit s ["set",i,"0"]
      let test ← fresh; let execute ← fresh; let step ← fresh; let stop ← fresh
      mark s test
      if (← get).observed.isSome then
        Observe.predicate "<" i bound (.condition (.result execute stop))
        modify fun st => {st with observed := st.observed.map fun o =>
          {o with counts := o.counts.push ⟨t,"0",bound,i,test,some execute,step,stop,none,none⟩}}
      emit s ["lt",i,bound,"->",execute,stop]; mark s execute
      let before := (← get).bounds.afterWrite
      modify fun b => {b with bounds := before}
      let _ ← withReader (fun c => {c with loops := some (stop,step)}) <| withScope do
        bind t {name := i, kind := .word, immutable := true}; statements body
      mark s step; emit s ["add",i,i,"1"]; jump s test; mark s stop
      modify fun b => {b with bounds := before}
    | _ => problem st.site "S_UNSUPPORTED" "statement requires a declared aggregate, owner, provider or task"
  return falls

/-- The entry check range excludes ownership setup and mutable parameter copies.
    It names only the guards required by callers with raw physical frames. -/
structure ProcedureGroup where
  declarations : Array Source.Declaration
  entryChecks : Std.Range

structure CompiledBody where
  lines : Array Source.Line
  helpers : Array Source.Declaration
  entryChecks : Std.Range
  observed : Option Frame.Observed := none

/-- A module declaration, or a package implementation of a shared declaration, supplies
    a typed body and its physical frame. Calls, refusals and publication use this layout. -/
def compileBody (path : String) (types : TypeEnv) (fn : CheckedFunction) (layout : ProcedureLayout)
    (links : Std.HashMap String ProcedureLayout) (providers : Std.HashMap String Provider.CallPlan := {})
    (procedureNames : Option (Std.HashSet String) := none)
    (ownerOperands : SiteMap (Array (Option Ownership.OperandTemp)) := {}) (observe := false) :
    Except String CompiledBody := do
  let start := fn.decl.name.toSite
  let body ← match fn.decl.value with
    | .function {body := .statements body,..} | .implements _ body => pure body
    | _ => failAt path start "S_SIGNATURE" "expected a function implementation"
  let assigned := writes body
  let reserved := Std.HashSet.ofList (layout.frame.formals.map (·.name))
  let compile : Emit Std.Range := do
    if (← read).hasOwners then Ownership.enter start fn layout
    let first := (← get).lines.size
    unless layout.checkedInputs do
      for ((_,ty),places) in fn.params.zip layout.inputs do
        if (kindOf types ty) matches .word | .boolean | .composite then
          Aggregate.guardValue guardScalar start ty places
    let past := (← get).lines.size
    for ((name,ty),places) in fn.params.zip layout.inputs do
      let kind := kindOf types ty
      let mut homes := places
      if assigned.contains name && (kind == .word || kind == .boolean || kind == .composite) then
        homes ← places.mapM fun old => do
          let home ← slot
          moveTo start home old
          return home
      let upper := match types.domain ty with
        | some d => if d.lower >= 0 then d.upper.toNat else limit
        | none => if kind == .boolean then 1 else limit
      bind (start.token name) {name := homes[0]!, tail := homes.extract 1 homes.size, type := some ty, kind, upper}
    if ← statements body then problem start "S_RETURN" "a value procedure must return on every path"
    emitReleases
    if (← get).refusalUsed then
      mark start "_refused"
      emit start (if layout.exits.isSome then ["fault"] else ["return","err"])
    return [first:past]
  let c : Context := {
    path, name := fn.decl.name.text, peers := {}, reserved, result := layout.outputs[0]?.getD ""
    assigned, types, fn := some fn, layout, links, providers, procedureNames, ownerOperands
    hasOwners := !types.resources.isEmpty || !types.ownerTypes.isEmpty || !types.privateCarriers.isEmpty
    hasHosts := fn.params.any fun (_,t) => t matches .host _ | .hostSlice _
  }
  let (entryChecks,b) ← Pass.finish (compile.run c) {observed := if observe then some {} else none}
  let locals := if b.locals.isEmpty then #[] else #[{number := start.line,column := start.column,file := some path,content := "locals"::b.locals.toList : Line}]
  return ⟨locals ++ fallthrough b.lines,b.helpers,entryChecks,b.observed⟩

def compileProcedure (path : String) (types : TypeEnv) (fn : CheckedFunction) (layout : ProcedureLayout)
    (links : Std.HashMap String ProcedureLayout) (providers : Std.HashMap String Provider.CallPlan := {})
    (procedureNames : Option (Std.HashSet String) := none)
    (ownerOperands : SiteMap (Array (Option Ownership.OperandTemp)) := {}) :
    Except String ProcedureGroup := do
  if let .function {body := .framed p lines,..} := fn.decl.value then
    let lines ← lines.mapM fun ln => do
      let content ← Source.Targets.mapInstruction ln.content fun n => pure ((links[n]?).map (·.name) |>.getD n)
      return {ln with content}
    let d := layout.declaration path fn.decl.name.toSite lines
    let d := if p.cold then {d with header := {d.header with content := (d.header.words.takeWhile (· != "in")) ++ "cold" :: (d.header.words.dropWhile (· != "in"))},
                                     procedure := some {d.procedure.get! with cold := true}} else d
    return ⟨#[d],[0:0]⟩
  let body ← compileBody path types fn layout links providers procedureNames ownerOperands
  let decl := layout.declaration path fn.decl.name.toSite body.lines
  return ⟨#[{decl with sourceSlots := layout.sourceSlots fn}] ++ body.helpers,body.entryChecks⟩

def lowerProcedureGroup (path : String) (types : TypeEnv) (fn : CheckedFunction) (layout : ProcedureLayout)
    (links : Std.HashMap String ProcedureLayout) (providers : Std.HashMap String Provider.CallPlan := {})
    (ownerOperands : SiteMap (Array (Option Ownership.OperandTemp)) := {}) :
    Except String (Array Source.Declaration) := do
  return (← compileProcedure path types fn layout links providers none ownerOperands).declarations

def lowerProcedure (path : String) (types : TypeEnv) (fn : CheckedFunction) (layout : ProcedureLayout)
    (links : Std.HashMap String ProcedureLayout) (providers : Std.HashMap String Provider.CallPlan := {}) :
    Except String Source.Declaration := do
  return (← lowerProcedureGroup path types fn layout links providers)[0]!

end Vive.Surface
