-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Syntax
import Vive.Surface.Inference
import Vive.Surface.Bounds
import Vive.Surface.Control
import Vive.Core.ByteLayout

namespace Vive.Surface
open Vive.Source (Line Signature Formal)

inductive Kind where
  | word | boolean | bytes | mutableBytes | words
  deriving BEq, Inhabited, Repr

private def frameKind : Option String → Option Kind
  | some "word" => some .word
  | some "bytes" => some .bytes
  | some "mutbytes" => some .mutableBytes
  | some "span" => some .words
  | _ => none

private structure Binding where
  name : String
  kind : Kind
  -- Arguments can share their incoming place until reassignment; view places stay borrowed.
  immutable : Bool := false
  upper : Nat := 2^64-1
  deriving Inhabited

private structure Value where
  operand : String
  kind : Kind := .word
  literal : Option Nat := none
  upper : Nat := wordMax
  lower : Nat := 0
  deriving Inhabited

private def constant (n : Nat) (kind : Kind := .word) : Value := ⟨toString n,kind,some n,n,n⟩
private abbrev limit := wordMax

private structure Context where
  path : String
  name : String
  peers : Std.HashMap String Signature
  reserved : Std.HashSet String
  result : String
  assigned : Std.HashSet String
  loops : Option (String × String) := none
  deriving Inhabited

private structure Build where
  vars : Std.HashMap String Binding := {}
  scope : Std.HashSet String := {}
  mutableHomes : Std.HashSet String := {}
  locals : Array String := #[]
  lines : Array Line := #[]
  serial : Nat := 0
  bounds : Bounds := {}
  differences : Std.HashMap String (String × Nat) := {}
  quotients : Std.HashMap String Quotient := {}
  products : Std.HashMap String Capacity := {}
  returned : Std.HashMap Nat String := {}
  refusalUsed : Bool := false
  deriving Inhabited

private def writes (xs : Array Stmt) : Std.HashSet String := Id.run do
  let mut found := {}
  let mut pending := xs.toList
  while !pending.isEmpty do
    let st := pending.head!
    pending := pending.tail!
    match st with
    | .assign t _ => found := found.insert t.text
    | .branch _ yes no => pending := yes.toList ++ no.toList ++ pending
    | .loop _ body | .count _ _ body => pending := body.toList ++ pending
    | _ => pure ()
  return found

private abbrev Emit := ReaderT Context (StateT Build (Except String))

private def problem (s : Site) (code message : String) : Emit α := do
  let c ← read
  throw s!"{c.path}:{s.line}:{s.column}: {code}: {message}"

private def emit (s : Site) (words : List String) : Emit Unit :=
  modify fun b => {b with lines := b.lines.push ⟨s.line,words,none⟩}

private def fresh : Emit String := do
  let c ← read
  let mut n := (← get).serial
  while c.reserved.contains s!"_s{n}" do n := n+1
  modify fun b => {b with serial := n+1}
  return s!"_s{n}"

private def localSlot (suffix : String) : Emit String := do
  let n ← fresh
  modify fun b => {b with locals := b.locals.push (n++suffix)}
  return n

private def slot := localSlot ":word"

private def mark (s : Site) (label : String) := emit s [label++":"]
private def jump (s : Site) (label : String) := emit s ["jump",label]

private def refusal : Emit String := do
  modify fun b => {b with refusalUsed := true}
  return "_refused"

private def findVar (t : Token) : Emit Binding := do
  let some v := (← get).vars[t.text]? | problem t.toSite "S_NAME" s!"unknown binding '{t.text}'"
  return v

private def bind (t : Token) (v : Binding) : Emit Unit := do
  let b ← get
  let mutableHomes := if (← read).assigned.contains t.text then b.mutableHomes.insert v.name else b.mutableHomes
  if b.scope.contains t.text then problem t.toSite "S_DUPLICATE" s!"duplicate local binding '{t.text}'"
  set {b with vars := b.vars.insert t.text v, scope := b.scope.insert t.text, mutableHomes}

private def withScope (action : Emit α) : Emit α := do
  let before ← get
  modify fun b => {b with scope := {}}
  let r ← action
  modify fun b => {b with vars := before.vars, scope := before.scope}
  return r

private def typed (s : Site) (v : Value) (k : Kind) : Emit Value := do
  unless v.kind == k do problem s "S_TYPE" "operand has the wrong Surface type"
  return v

private def scalar (s : Site) (v : Value) : Emit Value := do
  unless v.kind == .word || v.kind == .boolean do problem s "S_VIEW" "a view cannot be stored as a scalar"
  return v

private def opName : String → String
  | "+" | "+%" => "add" | "-" | "-%" => "sub" | "*" | "*%" => "mul"
  | "&" => "and" | "|" => "or" | "^" => "xor" | "<<" => "shl" | _ => "shr"

private def folded (t : Token) (a b : Nat) : Emit Value := do
  let bad := fun msg => problem (α := Value) t.toSite "S_CONSTANT" msg
  if let some cmp := comparison? t.text then
    let (x,y) := if cmp.swapped then (b.toUInt64,a.toUInt64) else (a.toUInt64,b.toUInt64)
    let v := cmp.op.eval x y != cmp.reversed
    return constant (if v then 1 else 0) .boolean
  if (t.text == "<<" || t.text == ">>") && b ≥ 64 then return ← bad "shift count must be in 0..63"
  if t.text == "-" && b > a then return ← bad "unsigned subtraction underflows"
  if (t.text == "/" || t.text == "%") && b == 0 then return ← bad "division by zero"
  let n := match t.text with
    | "+" => a+b | "-" => a-b | "*" => a*b | "/" => a/b | "%" => a%b
    | "+%" => (a+b).toUInt64.toNat | "-%" => (a.toUInt64-b.toUInt64).toNat
    | "*%" => (a*b).toUInt64.toNat | "<<" => a <<< b | ">>" => a >>> b
    | "&" => a &&& b | "|" => a ||| b | _ => a ^^^ b
  if n > limit then return ← bad "operation exceeds the unsigned word range"
  return constant n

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
  if (comparison? t.text).isSome then
    unless left.kind == right.kind && (left.kind == .word || (left.kind == .boolean && ["==","!="].contains t.text)) do
      problem s "S_TYPE" "comparison requires compatible scalar operands"
  else
    discard <| typed s left .word; discard <| typed s right .word
  if let some a := left.literal then
    if let some b := right.literal then return ← folded t a b
  let x := left.operand
  let y := right.operand
  let r ← slot
  if let some cmp := comparison? t.text then
    let (op,a,b) := cmp.operands x y
    let inv := cmp.reversed
    emit s ["select."++op,r,a,b,if inv then "0" else "1",if inv then "1" else "0"]
    return ⟨r,.boolean,none,1,0⟩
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
  let cap := b.bounds.capacity? x y
  if (t.text == "*" || t.text == "*%") && cap.isSome then
    modify fun b => {b with products := b.products.insert r cap.get!}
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

private def targetFrame (t : Token) : Emit (List Formal × Formal) := do
  let c ← read
  if t.text == c.name then problem t.toSite "S_UNSUPPORTED" "recursive Surface call"
  let some frame := c.peers[t.text]? | problem t.toSite "S_CALL" s!"unknown procedure '{t.text}'"
  let formals := frame.formals
  let some out := formals.getLast? | problem t.toSite "S_SIGNATURE" "expected a word result"
  let ins := formals.dropLast
  unless !out.live && out.type == some "word" && frame.ok.inheritEntry && frame.ok.fields == [out.name] &&
      frame.err.inheritEntry && frame.err.fields.isEmpty && ins.all (·.live) && formals.length == frame.entry.length do
    problem t.toSite "S_SIGNATURE" "this call needs a shared interface for its result frame"
  return (ins,out)

mutual
  private partial def value (e : Expr) : Emit Value := do
    match e with
    | .literal s n => literalValue s n
    | .boolean _ b => return constant (if b then 1 else 0) .boolean
    | .name t =>
      let v ← findVar t
      let range := (← get).bounds.ranges.getD v.name {}
      return ⟨v.name,v.kind,none,min range.upper (if v.kind == .boolean then 1 else v.upper),range.lower⟩
    | .unary op a =>
      if op.text == "-" && (a matches .literal _ 0) then return constant 0
      if op.text != "!" then problem op.toSite "S_UNSUPPORTED" "negation requires a signed domain"
      let x ← typed op.toSite (← value a) .boolean
      if let some n := x.literal then return constant (1-n) .boolean
      let r ← slot; emit op.toSite ["xor",r,x.operand,"1"]; return ⟨r,.boolean,none,1,0⟩
    | .binary op a b =>
      if op.text == "&&" || op.text == "||" then
        let r ← slot; let yes ← fresh; let no ← fresh; let done_ ← fresh
        discard <| condition e yes no
        mark op.toSite yes; emit op.toSite ["set",r,"1"]; jump op.toSite done_
        mark op.toSite no; emit op.toSite ["set",r,"0"]; mark op.toSite done_
        return ⟨r,.boolean,none,1,0⟩
      let left ← value a
      -- Core shifts already reduce their count modulo the word width. Preserve the Surface
      -- range for guarding overflow, and feed the shift its original count.
      if op.text == "<<" || op.text == ">>" then
        if let .binary mask base (.literal _ 63) := b then
          if mask.text == "&" then
            let count ← typed mask.toSite (← value base) .word
            let reduced := if let some n := count.literal then constant (n % 64) else {count with upper := min 63 count.upper}
            return ← arithmetic op left reduced
      arithmetic op left (← value b)
    | .call n args =>
      if n.text == "Word" then
        unless args.size == 1 do problem n.toSite "S_ARITY" "Word requires one operand"
        match args[0]! with
        | .index root s idx =>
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
          return {operand := r, upper := 2^(8*width)-1}
        | .field (.name t) field =>
          let v ← view t
          unless field.text == "len" do problem field.toSite "S_TYPE" "expected len"
          let r ← slot; emit field.toSite [if v.kind == .words then "span.len" else "bytes.len",r,v.name]
          return {operand := r}
        | a => typed a.site (← value a) .word
      else
        let (params,_) ← targetFrame n
        unless params.length == args.size do problem n.toSite "S_ARITY" s!"'{n.text}' expects {params.length} arguments"
        let mut actuals := #[]
        if (params.filter (fun p => p.type != some "word")).length > 1 then
          problem n.toSite "S_VIEW" "value calls admit one incoming view root"
        let mut window : Option (String × String × String × String) := none
        for (p,arg) in params.zip args.toList do
          let some k := frameKind p.type | problem n.toSite "S_SIGNATURE" "unsupported call argument"
          if k == .word then
            let v ← typed arg.site (← value arg) .word
            let actual ← slot; emit arg.site ["set",actual,v.operand]; actuals := actuals.push actual
          else
            let root := match arg with | .window root .. => root | _ => arg
            let .name name := root | problem arg.site "S_VIEW" "view arguments must name an incoming root"
            let v ← view name
            unless v.kind == k || (v.kind == .mutableBytes && k == .bytes) do
              problem arg.site "S_VIEW" "argument requires the declared view capability"
            if let .window _ site first stop := arg then
              let low ← typed first.site (← value first) .word
              let high ← typed stop.site (← value stop) .word
              let extent ← slot; let count ← slot
              emit site ["le",low.operand,high.operand,"else",← refusal]
              emit site [if k == .words then "span.len" else "bytes.len",extent,v.name]
              emit site ["le",high.operand,extent,"else",← refusal]
              emit site ["sub",count,high.operand,low.operand]
              if k == .words then
                let child ← localSlot "?:span"
                window := some (child,v.name,low.operand,count)
                actuals := actuals.push child
              else actuals := actuals.push s!"{v.name}[{low.operand},{count}]"
            else actuals := actuals.push v.name
        let r ← slot
        let invoke := ["call",n.text] ++ actuals.toList ++ [r]
        if let some (child,parent,first,count) := window then
          let yes ← fresh; let no ← fresh
          emit n.toSite ["span.open",child,parent,first,count,"else",← refusal]
          emit n.toSite (invoke ++ ["->",yes,no])
          mark n.toSite no; emit n.toSite ["drop",child]; jump n.toSite (← refusal)
          mark n.toSite yes; emit n.toSite ["drop",child]
        else emit n.toSite (invoke ++ ["else",← refusal])
        return {operand := r}
    | .field .. | .index .. | .window .. =>
      problem e.site "S_TYPE" "a view projection requires an explicit result domain"

  private partial def condition (e : Expr) (yes no : String) : Emit (Bounds × Bounds) := do
    let before := (← get).bounds
    match e with
    | .unary op arg => if op.text == "!" then return (← condition arg no yes).swap
    | .binary op a b =>
      if op.text == "&&" || op.text == "||" then
        let next ← fresh
        let both := op.text == "&&"
        let (ay,an) ← condition a (if both then next else yes) (if both then no else next)
        mark op.toSite next
        modify fun b => {b with bounds := if both then ay else an}
        let (byes,bno) ← condition b yes no
        modify fun b => {b with bounds := before}
        return if both then (byes,before) else (before,bno)
      if let some cmp := comparison? op.text then
        let x ← value a; let y ← value b
        unless x.kind == y.kind && (x.kind == .word || (x.kind == .boolean && ["==","!="].contains op.text)) do
          problem op.toSite "S_TYPE" "comparison requires compatible scalar operands"
        let (test,l,r) := cmp.operands x.operand y.operand
        let inv := cmp.reversed
        emit op.toSite [test,l,r,"->",if inv then no else yes,if inv then yes else no]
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
    emit e.site ["eq",x.operand,"1","->",yes,no]
    return (before,before)
end

private def assignTo (s : Site) (place : String) (v : Value) : Emit Unit := do
  if place != v.operand then emit s ["set",place,v.operand]

private partial def statements (xs : Array Stmt) : Emit Bool := do
  let mut falls := true
  for st in xs do
    unless falls do problem ⟨(← get).lines.back!.number,1⟩ "S_UNSUPPORTED" "unreachable statement"
    match st with
    | .ret s none => jump s (← refusal); falls := false
    | .ret s (some expr) =>
      let v ← typed s (← value expr) .word
      -- Share the whole constant-return tail. Branches can reach it directly after inlining.
      if let some n := v.literal then
        if let some label := (← get).returned[n]? then
          jump s label; falls := false; continue
        let label ← fresh
        mark s label; modify fun b => {b with returned := b.returned.insert n label}
      assignTo s (← read).result v; emit s ["return","ok"]; falls := false
    | .bind t ty e =>
      let v ← scalar t.toSite (← value e)
      if let some annotation := ty then
        let k ← match annotation.text with
          | "Word" => pure Kind.word | "Bool" => pure Kind.boolean
          | _ => problem annotation.toSite "S_TYPE" "unknown binding type"
        discard <| typed t.toSite v k
      let home ← slot
      assignTo t.toSite home v
      let mutableBinding := (← read).assigned.contains t.text
      bind t ⟨home,v.kind,false,if mutableBinding then limit else v.upper⟩
      unless mutableBinding do forwardFacts home v.operand
    | .assign t e =>
      let prior ← findVar t
      if prior.immutable then problem t.toSite "S_CONTROL" "count iteration indices cannot be assigned"
      let v ← scalar t.toSite (← typed t.toSite (← value e) prior.kind)
      assignTo t.toSite prior.name v
      modify fun b => {b with bounds := b.bounds.afterWrite}
    | .store t idx rhs =>
      let root ← findVar t
      unless root.kind == .mutableBytes do problem t.toSite "S_VIEW" "byte store requires an edit root"
      let i ← typed idx.site (← value idx) .word; let v ← typed rhs.site (← value rhs) .word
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
      let fy ← withScope (statements yes)
      let afterYes := (← get).bounds
      if no.isEmpty then
        mark cond.site n; modify fun b => {b with bounds := if fy then before.afterWrite else bad}
      else
        let join_ ← fresh
        if fy then jump cond.site join_
        mark cond.site n; modify fun b => {b with bounds := bad}
        let fn_ ← withScope (statements no)
        falls := fy || fn_
        if fy then mark cond.site join_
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
      mark s test; emit s ["lt",i,bound,"->",execute,stop]; mark s execute
      let before := (← get).bounds.afterWrite
      modify fun b => {b with bounds := before}
      let _ ← withReader (fun c => {c with loops := some (stop,step)}) <| withScope do
        bind t ⟨i,.word,true,limit⟩; statements body
      mark s step; emit s ["add",i,i,"1"]; jump s test; mark s stop
      modify fun b => {b with bounds := before}
  return falls

/-- A Surface body writes only its selected result. Caller-owned scalar inputs are captured as values. -/
def lowerBody (path : String) (decl : Source.Procedure) (peers : Std.HashMap String Signature)
    (destination : Option String) (stmts : Array Stmt) (s : Site) : Except String (Array Line) := do
  checkDomains path stmts
  unless validName decl.name && decl.name != "Word" && decl.name != "Bool" do
    failAt path s "S_SYNTAX" s!"invalid Surface procedure name {decl.name}"
  let formals := decl.frame.formals
  let reserved := Std.HashSet.ofList (formals.map (·.name))
  if formals.length != decl.frame.entry.length then failAt path s "S_SIGNATURE" "a physical body requires ordinary input places"
  for f in formals do
    if f.live && !validName f.name then failAt path s "S_SYNTAX" s!"invalid Surface parameter name {f.name}"
  let outputs := formals.filter (!·.live)
  let result ← match destination with
    | some n => do
      unless outputs.isEmpty && formals.any (fun f => f.name == n && f.type == some "word" && !f.byValue) &&
          (decl.frame.ok.inheritEntry || decl.frame.ok.fields.contains n) do
        failAt path s "S_SIGNATURE" "the return destination must be a retained writable word"
      pure n
    | none => do
      let [o] := outputs | failAt path s "S_SIGNATURE" "expected one fresh word result"
      unless o.type == some "word" && decl.frame.ok.fields.contains o.name && !decl.frame.err.fields.contains o.name do
        failAt path s "S_SIGNATURE" "a value body initializes one fresh word on success"
      pure o.name
  let act : Emit Unit := do
    let mut viewCount := 0
    let mut spanCount := 0
    for f in formals do
      if !f.live then continue
      let some k := frameKind f.type | problem s "S_SIGNATURE" s!"unsupported Surface parameter '{f.name}'"
      if k == .words then spanCount := spanCount+1
      if k == .bytes || k == .mutableBytes then viewCount := viewCount+1
      if k == .word && (← read).assigned.contains f.name then
        let home ← slot; emit s ["set",home,f.name]; bind ⟨s,f.name⟩ ⟨home,k,false,limit⟩
      else bind ⟨s,f.name⟩ ⟨f.name,k,false,limit⟩
    if viewCount > 1 || spanCount > 1 || (viewCount != 0 && spanCount != 0) then problem s "S_VIEW" "multiple incoming view roots require a shared interface"
    if ← statements stmts then problem s "S_RETURN" "a value procedure must return on every path"
    if (← get).refusalUsed then mark s "_refused"; emit s ["return","err"]
  let (_,b) ← (act.run ⟨path,decl.name,peers,reserved,result,writes stmts,none⟩).run {}
  let locals := if b.locals.isEmpty then #[] else #[⟨s.line,"locals"::b.locals.toList,none⟩]
  return locals ++ fallthrough b.lines

end Vive.Surface
