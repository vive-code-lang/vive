-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Decode
import Vive.Surface.IntegerOp
import Vive.Surface.Lexer
import Vive.Surface.Syntax.Lists

/-! Recursive readers for Surface expressions and statements. Consumers of
    their results can import Syntax.Tree or Syntax.Declarations directly. -/
namespace Vive.Surface

open scoped Pass.Recursion

/-- A plain replacement or a numeric update of a binding or single field. -/
def Parser.assignmentOp (dotted : Bool) : Parse (Option Token) := do
  if ← accept "=" then return none
  let t ← peek
  unless (IntegerOp.parse? t.text).isSome do
    if dotted then parseError t "S_UNSUPPORTED" "dotted statement is outside field replacement"
    else syntaxError t s!"expected =, found {t.text}"
  discard take
  expect "="
  return some t

@[inline] def Parser.updated (op : Option Token) (prior rhs : Expr) : Expr :=
  op.elim rhs (fun t => .binary t prior rhs)

/-- The two markers form one statement operator only when adjacent. -/
@[inline] def Parser.unitStep (a b : Token) :=
  (a.text == "+" || a.text == "-") && b.text == a.text && b.line == a.line && b.column == a.endColumn

abbrev Parser.replacement (dotted : Bool) (prior : Expr) (rhs : Parse Expr) : Parse Expr := do
  let first ← peek
  if unitStep first (← peekAt 1) then
    discard take
    -- Elaboration keys expressions by source position. Keep the operator
    -- on the first sign and give its implied operand the second sign.
    let second ← take
    return .binary first prior (.literal (second.toSite.token "1") 1)
  let op ← assignmentOp dotted
  return updated op prior (← rhs)

def Parser.setMember (t : Token) : Parse Expr := do
  if t.text == "-" then
    let n ← take
    return .unary t (.literal n (← number n))
  if t.text.front.isDigit then return .literal t (← number t)
  let member ← if validName t.text then openedLiteral? t else pure none
  let some literal := member | syntaxError t "expected a literal set member"
  return literal

/-- The range head already matched a projected identifier. Resolve its
    place in the caller, including a local with a keyword spelling. -/
def Parser.rangeSource : Parse Expr := do
  let root ← take
  let mut source := (← get).placeExpr root
  while ← accept "." do source := .field source (← identifier)
  return source

def Parser.projectedArgument (gap : Token) : Parse Expr := do
  return .field (← Parser.rangeSource) gap

def Parser.windowPrefix? (logical : Bool) : Parse (Option Token) := do
  let t ← peek
  if logical && (t.text == ".." || t.text == "..=") then return some (← take)
  return none

/-- A window carries one offset and either a count or a marked endpoint. -/
inductive Subscript where
  | index (position : Expr)
  | window (first count : Expr)

def Subscript.select (base : Expr) (site : Site) : Subscript → Expr
  | .index i => .index base site i
  | .window i n => .window base site i n

@[inline] def Parser.subscript (logical : Bool) (read : Parse Expr) : Parse Subscript := do
  let interval (dots : Token) (first : Expr) := do
    let stop ← if (← peek).text == "]" then do
      unless dots.text == ".." do syntaxError dots "an inclusive window needs a last index"
      pure (.name dots)
    else read
    pure (Subscript.window first (.windowExtent dots first stop))
  if let some dots ← windowPrefix? logical then return ← interval dots (.literal dots 0)
  if logical && (← peek).text == "@" then
    let marker ← take
    return .index (.unary marker (← read))
  let first ← read
  if let some dots ← windowPrefix? logical then return ← interval dots first
  if ← accept (if logical then "," else "..") then return .window first (← read)
  return .index first

open Lean.Order in
@[partial_fixpoint_monotone] theorem Parser.subscript_mono {γ : Type} [PartialOrder γ]
    (logical : Bool) (read : γ → Parse Expr) (hf : monotone read) :
    monotone (fun k => Parser.subscript logical (read k)) := by
  unfold Parser.subscript
  repeat' first | assumption | apply monotone_const | monotonicity

@[inline] def Parser.selectMember (base : Expr) (field : Token) (logical : Bool)
    (read : Parse Expr) : Parse Expr := do
  unless base.methodCandidate logical (← peek) do return .field base field
  let method ← Parser.applicationName field
  unless ← accept "(" do return .field base field
  Parser.recordCall method.methodSuffix
  return .call method.methodSuffix (#[base] ++ (← Parser.arguments read))

open Lean.Order in
@[partial_fixpoint_monotone] theorem Parser.selectMember_mono {γ : Type} [PartialOrder γ]
    (base : Expr) (field : Token) (logical : Bool) (read : γ → Parse Expr) (hf : monotone read) :
    monotone (fun k => Parser.selectMember base field logical (read k)) := by
  unfold Parser.selectMember
  repeat' first | assumption | apply monotone_const | monotonicity

/-- A conditional in return position needs no temporary result or join.
    Each continuation returns with the facts established by the condition. -/
def Expr.returnAt (marker : Site) (e : Expr) : Stmt :=
  match e with
  | .matchValue {text := "if", ..} test ⟨[(_,_,then_,yes),(_,_,else_,no)]⟩ =>
    .branch test #[yes.returnAt then_.toSite] #[no.returnAt else_.toSite]
  | _ => .ret marker (some e)
termination_by sizeOf e
decreasing_by all_goals simp_wf; omega

/-- Attach the original statement head even when a returned match
    places its control-flow node at a different token. -/
@[inline] def Parser.locatedStatement (head : Token) (stmt : Stmt) : Parse Stmt := do
  if (← get).recordHeads then
    modify fun c => {c with statementHeads := c.statementHeads.insert (stmt.site.line,stmt.site.column) head}
  return stmt

/-- A return statement and a concise function body use the same result reader. -/
@[inline] def Parser.returned (head : Token) (read : Parse Expr) : Parse Stmt := do
  if (← peek).text == "match" then
    let matched ← take
    let value ← read
    let arms ← Parser.matchArms fun tag payload arrow => do
      let result ← read
      expect ";"
      -- Custody facts are keyed by statement site. Each arm needs its own
      -- authored site rather than sharing the outer return marker.
      let arm ← Parser.locatedStatement arrow (result.returnAt arrow.toSite)
      return (tag,payload,#[arm])
    expect ";"
    return .matchValue matched value arms
  let e ← read
  expect ";"
  return e.returnAt head.toSite

open Lean.Order in
@[partial_fixpoint_monotone] theorem Parser.returned_mono {γ : Type} [PartialOrder γ]
    (head : Token) (read : γ → Parse Expr) (hf : monotone read) :
    monotone (fun k => Parser.returned head (read k)) := by
  unfold Parser.returned
  repeat' first | assumption | apply monotone_const | monotonicity

@[inline] def Parser.actualValue (logical : Bool) (read : Parse Expr) : Parse Expr := do
  let c ← get
  if logical && c.separatedMode c.pos then
    let mode ← take
    discard take
    return .unary mode (← read)
  read

open Lean.Order in
@[partial_fixpoint_monotone] theorem Parser.actualValue_mono {γ : Type} [PartialOrder γ]
    (logical : Bool) (read : γ → Parse Expr) (hf : monotone read) :
    monotone (fun k => Parser.actualValue logical (read k)) := by
  unfold Parser.actualValue
  repeat' first | assumption | apply monotone_const | monotonicity

mutual
  def expression (minimum : Nat := 1) : Parse Expr := do
    let t ← peek
    let c ← get
    if c.logicalFrame && accessPrefix t.text (← peekAt 1).text then
      discard take
      return .unary t (← expression 12)
    let spelling := if c.hasPlace t.text then "" else t.text
    let first ← Parser.primary t c.logicalFrame spelling
    let lhs ← Parser.postfix c.logicalFrame first
    Parser.operators c.logicalFrame minimum lhs
  partial_fixpoint

  def Parser.primary (t : Token) (logical : Bool) (spelling : String) : Parse Expr := do
    match spelling with
    | ".." => do
      unless logical do syntaxError t "expected an expression"
      discard take
      let zero ← peek
      expect "0"
      pure (.unary t (.literal zero 0))
    | "if" => do
      discard take
      let test ← expression
      let then_ ← peek
      expect "then"
      let yes ← expression
      let else_ ← peek
      expect "else"
      let no ← expression
      if logical then return .call {t with text := "if word"} #[test,yes,no]
      return .matchValue t test #[({then_ with text := "true"},#[],then_,yes),
                                  ({else_ with text := "false"},#[],else_,no)]
    | "!" | "-" | "~" => do discard take; pure (.unary t (← expression 12))
    | "match" => do
      if logical then parseError t "S_UNSUPPORTED" "scalar match values require ordinary Source expressions"
      discard take
      let value ← expression
      let arms ← Parser.matchArms fun tag names arrow => do
        let arm ← expression
        expect ";"
        return (tag,names,arrow,arm)
      pure (.matchValue t value arms)
    | "await" => do discard take; pure (.awaitTask t (← expression 12))
    | "spawn" => do discard take; let group ← identifier; pure (.spawn group (← block))
    | "true" | "false" => do discard take; pure (.boolean t.toSite (t.text == "true"))
    | "(" => do discard take; let e ← expression; expect ")"; pure e
    | "[" => do
      unless logical do syntaxError t "expected an expression"
      Parser.brackets expression
    | "." => do
      unless logical do syntaxError t "expected an expression"
      discard take
      expect "("
      return .call t (← Parser.arguments (Parser.argument logical))
    | _ => do
      if logical && Core.ByteLiterals.quoted t.text then discard take; pure (.name t)
      else if t.isDecimal then discard take; pure (.name t)
      else if t.text.front.isDigit then discard take; pure (.literal t (← number t))
      else
        let root ← Parser.applicationName (← identifier)
        let mut fields := #[]
        while ← accept "." do fields := fields.push (← Parser.applicationName (← identifier))
        if ← accept "(" then
          let name := callName root fields
          Parser.recordCall name
          return .call name (← Parser.arguments (Parser.argument logical))
        else pure ((← get).fieldExpr root fields)
  partial_fixpoint

  def Parser.argument (logical : Bool) : Parse Expr := do
    if logical && (← get).hasOperandLabel then
      let (label,colon) ← Parser.operandLabel
      return .binary colon (.name label) (← Parser.actualValue logical expression)
    unless logical && (← peek).text == ".." do
      return ← Parser.actualValue logical expression
    let gap ← take
    let next ← peek
    if next.text == ")" || next.text == "," then return .name gap
    if Identifier.valid next.text && !["true","false"].contains next.text then
      return ← Parser.projectedArgument gap
    let negative ← accept "-"
    let t ← peek
    unless t.text.front.isDigit || (!negative && (t.text == "true" || t.text == "false")) do
      syntaxError t "expected a scalar literal after '..'"
    let value ← Parser.primary t logical t.text
    return .unary gap (if negative then .unary next value else value)
  partial_fixpoint

  def Parser.postfix (logical : Bool) (first : Expr) : Parse Expr := do
    let mut lhs := first
    repeat
      let next ← peek
      if next.text == "." then
        discard take
        lhs ← Parser.selectMember lhs (← identifier) logical (Parser.argument logical)
      else if next.text == "[" then
        discard take
        let sub ← Parser.subscript logical expression <* expect "]"
        lhs := sub.select lhs next.toSite
      else if next.text == "?" then lhs := .propagate (← take) lhs
      else break
    return lhs
  partial_fixpoint

  def Parser.operators (logical : Bool) (minimum : Nat) (lhs : Expr)
      (compared := false) : Parse Expr := do
    let op ← peek
    let membership := logical && op.text == "in"
    let power := if membership then 4 else Parser.power op.text
    if power < minimum then return lhs
    let compare := power == 4
    if compare && compared then
      syntaxError op "comparison operators require explicit grouping"
    discard take
    let next ← if membership then Parser.membership op lhs
      else do pure (.binary op lhs (← expression (power+1)))
    Parser.operators logical minimum next compare
  partial_fixpoint

  def Parser.membership (op : Token) (lhs : Expr) : Parse Expr := do
    if Core.ByteLiterals.quoted (← peek).text then
      return .call {op with text := "in bytes"} #[lhs,.name (← take)]
    if ← accept "[" then
      let mut args := #[lhs]
      unless ← accept "]" do
        repeat
          args := args.push (← Parser.setMember (← take))
          if ← accept "]" then break
          expect ","
      return .call {op with text := "in []"} args
    let low ← expression 5
    let inclusive ← accept "..="
    unless inclusive do expect ".."
    let high ← expression 5
    return .call {op with text := if inclusive then "in ..=" else "in .."} #[lhs,low,high]
  partial_fixpoint

  def block : Parse (Array Stmt) := Parser.braces statement
  partial_fixpoint

  /-- A single return has the same local scope as a braced branch. -/
  def branchBody : Parse (Array Stmt) := do
    let t ← peek
    match t.text with
    | "{" => block
    | "return" => return #[← statement]
    | _ => syntaxError t "expected a block or explicit return"
  partial_fixpoint

  def statement : Parse Stmt := do
    let t ← peek
    Parser.locatedStatement t (← statementFrom t)
  partial_fixpoint

  def statementFrom (t : Token) : Parse Stmt := do
    match t.text with
    | "return" =>
      discard take
      if ← accept ";" then return .ret t.toSite none
      Parser.returned t expression
    | "if" =>
      discard take
      let cond ← expression
      let yes ← branchBody
      let mut no := #[]
      if ← accept "else" then
        if (← peek).text == "if" then
          no := #[← statement]
        else no ← branchBody
      return .branch cond yes no
    | "while" =>
      discard take; let e ← expression; return .loop e (← block)
    | "for" =>
      discard take
      let n ← identifier
      expect "in"
      discard <| accept "0"
      expect ".."
      let bound ← expression; return .count n bound (← block)
    | "break" | "continue" => discard take; expect ";"; return .transfer t
    | "view" =>
      discard take; let n ← identifier; expect ":="
      let e ← expression; expect ";"; return .capture n e
    | "scope" =>
      discard take; let n ← identifier; return .taskScope n (← block)
    | "using" =>
      discard take; let policy ← take
      unless ["keep","replace"].contains policy.text do parseError policy "S_SCOPE" "failure scope requires an explicit keep or replace policy"
      let n ← identifier; expect ":="; let e ← expression; expect ";"
      unless e matches .call .. do
        liftM <| failAt (← get).path e.site "S_SCOPE" "failure scope requires a direct owner acquisition without postfix propagation"
      return .usingOwner policy n e
    | "match" =>
      discard take
      let e ← expression
      let arms ← Parser.matchArms fun tag payload _ => do
        return (tag,payload,← branchBody)
      return .matchValue t e arms
    | "(" =>
      discard take
      let mut names := #[← identifier]
      unless ← accept "," do syntaxError (← peek) "record bindings require a comma, including a singleton"
      while (← peek).text != ")" do
        names := names.push (← identifier)
        unless ← accept "," do break
      expect ")"; expect ":="; let e ← expression; expect ";"; return .unpack t names e
    | _ =>
      if reserved t.text || t.text == "{" then parseError t "S_UNSUPPORTED" "statement is outside scalar-0"
      let name ← identifier
      if ← accept "[" then
        let idx ← expression; expect "]"; expect "="
        let e ← expression; expect ";"; return .store name idx e
      if ← accept "." then
        let field ← identifier
        if (← peek).text == "." then parseError (← peek) "S_UNSUPPORTED" "field replacement accepts one declared field"
        let e ← Parser.replacement true (.field (.name name) field) expression
        expect ";"
        return .assignField name field e
      if (← peek).text == "(" then
        let names ← Parser.patternPayloads; expect ":="; let e ← expression; expect "else"
        return .patternBind name names e (← branchBody)
      let ty ← if ← accept ":" then do
        let first ← peek; let annotation ← typeRef; pure <| some {first with text := annotation.spelling}
        else pure none
      if ← accept ":=" then
        let e ← expression
        if ty.isNone then
          if ← accept "else" then return .patternBind name #[] e (← branchBody)
        expect ";"
        return .bind name ty e
      if ty.isSome then syntaxError name "type annotation requires a binding"
      let e ← Parser.replacement false (.name name) expression
      expect ";"
      return .assign name e
  partial_fixpoint
end

def parseBody (path source : String) (line : Nat) (collect := false) : Except String (Array Stmt × List String) := do
  let run : Parse (Array Stmt) := do let b ← block; expect "<eof>"; return b
  let (body,c) ← Pass.finish run {path,tokens := ← lex path source line,
                                   collectedCalls := if collect then some [] else none}
  return (body,c.collectedCalls.getD [])

end Vive.Surface
