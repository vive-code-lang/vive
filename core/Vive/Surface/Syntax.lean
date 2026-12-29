-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Decode
import Vive.Surface.Frame.Logical.SetList
import Vive.Surface.Intrinsic.Values
import Vive.Surface.IntegerOp
import Vive.Surface.Syntax.Lists

/-! Read expressions and assignment operators in the enclosing lexical scope. -/
namespace Vive.Surface

open scoped Pass.Recursion

/-- Bare storage initializers take their element type from context. -/
def allocationType? (name : String) : Option String :=
  let init? (ty : String) :=
    let op := ty ++ ".init"
    if name == op then some ty
    else if name.startsWith (op ++ "<") then some (ty ++ name.drop op.length)
    else none
  if name == "owner.new" || name == "owner.from" then some "owner"
  else init? "buffer" <|> init? "slots"

/-- Resident transfers put their destination last. A loan names it first. -/
inductive ResidentRead where
  | take | indexed | loan

def ResidentRead.ofName? : String → Option ResidentRead
  | "buffer.take" | "compact.next" | "compact.next_back" => some .take
  | "slots.take" => some .indexed
  | "compact.last" => some .loan
  | _ => none

def qualifiedIntrinsic (name : String) :=
  (ResidentRead.ofName? name).isSome || (allocationType? name).isSome || (Core.IR.LaneOp.parse? name).isSome

/-- Resolve reserved spellings after reading the full call target. -/
def Cursor.expressionTarget (c : Cursor) (first root : Token) (members : Array Token) : Token := Id.run do
  let root := match root.role with
    | .rowPlace cell => if c.hasPlaceAt root then root.atCell cell else root
    | _ => root
  let t := callName root members
  let rootName := first.operandName.text
  let lookup := fun (_ : Unit) => (c.values?.bind (·.operation? t)).getD t
  if rootName.front == '`' then return lookup ()
  if members.isEmpty then
    let name := t.operandName.text
    let builtin := if name.back == '>' then
      (c.tokenAt c.pos).text == ")" && (Source.LayoutQuery.fromCall? (name.takeWhile (· != '<'))).isSome
      else valueIntrinsic name
    if builtin then return {t with text := name, role := .intrinsic}
  else if !(members.back!.role matches .declared ..) then
    let builtinRoot := rootName == "lane" || rootName == "owner" || rootName == "buffer" || rootName == "slots" || rootName == "compact"
    if builtinRoot then
      let name := t.operandName.text
      if qualifiedIntrinsic name then return {t with text := name, role := .intrinsic}
    if members.back!.text == "from_bits" then
      let owner := t.text.dropRight ".from_bits".length
      if let some name := c.encoding? t owner (c.hasPlace owner) then
        return {t with role := .fromBits name}
  return lookup ()

/-- A selected byte order still uses the receiver's located fields. -/
def Cursor.applyTarget (c : Cursor) (target root : Token) (fields : Array Token) (args : Array Expr) :=
  if args.size == 1 && !fields.isEmpty && c.hasPlaceAt root &&
      (Core.PackedFormat.scalar? (fields.back!.text ++ "le")).isSome then
    let receiver := fields.pop.foldl (selectedField c.values?) (c.placeExpr root)
    -- A bare qualifier can also name an imported procedure.
    if receiver matches .name _ then target.callExpr args
    else Expr.call fields.back!.methodSuffix (#[receiver] ++ args)
  else target.callExpr args

/-- A plain replacement or a numeric update of a binding or single field. -/
def Parser.assignmentOp : Parse (Option Token) := do
  if ← acceptKeyword "=" then return none
  let t ← peek
  unless (IntegerOp.parse? t.text).isSome do
    syntaxError t s!"expected =, found {t.text}"
  takeKeyword
  expectKeyword "="
  return some t

@[inline] def Parser.updated (op : Option Token) (prior rhs : Expr) : Expr :=
  op.elim rhs (fun t => .binary t prior rhs)

/-- The two markers form one statement operator only when adjacent. -/
@[inline] def Parser.unitStep (a b : Token) :=
  (a.text == "+" || a.text == "-") && b.text == a.text && b.line == a.line && b.column == a.endColumn

/-- The range head already matched a projected identifier. Resolve its
    place in the caller, including a local with a keyword spelling. -/
def Parser.rangeSource : Parse Expr := do
  let root ← take
  let c ← get
  let mut source := c.placeExpr root.receiverName
  while ← accept "." do source := selectedField c.values? source (← identifier).unquoted
  return source

def Parser.projectedArgument (gap : Token) : Parse Expr := do
  return .field (← Parser.rangeSource) gap

def Parser.windowPrefix? : Parse (Option Token) := do
  let t ← peek
  if t.text == ".." || t.text == "..=" then return some (← take)
  return none

/-- A window carries one offset and either a count or a marked endpoint. -/
inductive Subscript where
  | index (position : Expr)
  | window (first count : Expr)

def Subscript.select (base : Expr) (site : Site) (symbols : Option ValueNames) : Subscript → Expr
  | .index i => .index base site i
  | .window i n => .window (selectedParent symbols base site .window) site i n

@[inline] def Parser.subscript (read : Parse Expr) : Parse Subscript := do
  let interval (dots : Token) (first : Expr) := do
    let stop ← if (← peek).text == "]" then do
      unless dots.text == ".." do syntaxError dots "an inclusive window needs a last index"
      pure (.name dots)
    else read
    pure (Subscript.window first (.windowExtent dots first stop))
  if let some dots ← windowPrefix? then return ← interval dots (.literal dots 0)
  if (← peek).text == "@" then
    let marker ← take
    return .index (.unary marker (← read))
  let first ← read
  if let some dots ← windowPrefix? then return ← interval dots first
  if ← accept "," then return .window first (← read)
  return .index first

open Lean.Order in
@[partial_fixpoint_monotone] theorem Parser.subscript_mono {γ : Type} [PartialOrder γ]
    (read : γ → Parse Expr) (hf : monotone read) :
    monotone (fun k => Parser.subscript (read k)) := by
  unfold Parser.subscript
  repeat' first | assumption | apply monotone_const | monotonicity

@[inline] def Parser.selectMember (base : Expr) (field : Token)
    (read : Parse Expr) : Parse Expr := do
  let symbols := (← get).values?
  unless base.methodCandidate (← peek) do return selectedField symbols base field.unquoted
  let method ← Parser.applicationName field
  unless ← acceptKeyword "(" do return selectedField symbols base method
  return .call method.methodSuffix (#[base] ++ (← Parser.arguments read))

open Lean.Order in
@[partial_fixpoint_monotone] theorem Parser.selectMember_mono {γ : Type} [PartialOrder γ]
    (base : Expr) (field : Token) (read : γ → Parse Expr) (hf : monotone read) :
    monotone (fun k => Parser.selectMember base field (read k)) := by
  unfold Parser.selectMember
  repeat' first | assumption | apply monotone_const | monotonicity

/-- Parentheses keep a zero initializer in one position. A bare
    range can still fill a tuple, return, or call. -/
def Expr.grouped : Expr → Expr
  | e@(.unary t v) => if t.text == ".." then .unary {t with role := .initializer} v else e
  | e => e

/-- A substituted signed numeral is one operand. Its sign cannot
    start subtraction and its grouping cannot open a call. -/
@[inline] def Token.negativeCell (t : Token) :=
  Vive.Surface.negativeCell t.text

/-- Plain lists already have separators. In an expression list, accepting
    `5 -2` as subtraction would silently change a plain list when a comma
    is appended. Check each member, not nested arithmetic or signed bounds. -/
def Cursor.memberSign (c : Cursor) :=
  if c.tokenAt.text == "-" then c.pos+2 else c.pos+1

def Cursor.ambiguousMember (c : Cursor) : Bool :=
  let i := c.memberSign
  if h : i+1 < c.tokens.size then
    c.tokens[i].signsNumber c.tokens[i+1] && Column.separated c.tokens i &&
      -- Unquoted expression prefixes are not names here.
      !(c.tokenAt.text matches "if" | "await") && Frame.Logical.SetList.cellHead c.tokens c.pos
  else false

def checkMemberStart : Parse Unit := do
  let c ← get
  if c.ambiguousMember then
    syntaxError (c.tokenAt c.memberSign) "ambiguous set member: put a comma before the negative number or parenthesize the subtraction"

mutual
  def expression (minimum : Nat := 1) : Parse Expr := do
    let t ← peek
    if accessPrefix t.text (← peekAt 1).text then
      takeKeyword
      return .unary t (← expression 12)
    let first ← Parser.primary t t.text
    let lhs ← Parser.postfix (t.integerValue first)
    Parser.operators minimum lhs
  partial_fixpoint

  def Parser.primary (t : Token) (spelling : String) : Parse Expr := do
    match spelling with
    | ".." => do
      takeKeyword
      let zero ← peek
      expect "0"
      pure (.unary t (.literal zero 0))
    | "if" => do
      takeKeyword
      let test ← expression
      expectKeyword "then"
      let yes ← expression
      expectKeyword "else"
      let no ← expression
      return .call {t with text := "if word"} #[test,yes,no]
    | "!" | "-" | "~" => do takeKeyword; pure (.unary t (← expression 12))
    | "match" => syntaxError t "use match as a statement or a whole binding"
    | "await" => do takeKeyword; pure (.awaitTask t (← expression 12))
    | "spawn" => syntaxError t "bind the task ticket in a scope"
    | "true" | "false" => do discard take; pure (.boolean t.toSite (t.text == "true"))
    | "(" => do discard take; let e ← expression; expect ")"; pure e.grouped
    | "[" => Parser.brackets expression
    | "." => do
      discard take
      let head ← if (← peek).text == "(" then pure t else do
        let tag ← identifier
        pure {t with text := "." ++ tag.operandName.unquoted.text, role := .constructor}
      expectKeyword "("
      return .call head (← Parser.arguments Parser.argument)
    | _ => do
      if Core.ByteLiterals.quoted t.text then discard take; pure (.name t)
      else if t.isDecimal then discard take; pure (.name t)
      else if t.text.front.isDigit then discard take; pure (.literal t (← number t))
      else if t.negativeCell then
        discard take
        let digits := {t with text := t.text.drop 1}
        let v ← if digits.isDecimal then pure (Expr.name digits) else pure (.literal digits (← number digits))
        pure (.unary {t with text := "-"} v)
      else
        let root ← Parser.applicationName (← identifier)
        let mut fields := #[]
        while ← accept "." do fields := fields.push (← Parser.applicationName (← identifier))
        if ← acceptKeyword "(" then
          let c ← get
          let name := c.expressionTarget t root fields
          return c.applyTarget name root fields (← Parser.arguments Parser.argument)
        else return (← get).fieldExpr root fields
  partial_fixpoint

  def Parser.argument : Parse Expr := do
    if (← get).hasOperandLabel then
      let (label,colon) ← Parser.operandLabel
      return .binary colon (.name label) (← expression)
    let gap ← peek
    unless gap.text == ".." do return ← expression
    takeKeyword
    let next ← peek
    if next.text == ")" || next.text == "," then return .name gap
    if Frame.placeWord next.text && !booleanWord next.text then
      return ← Parser.projectedArgument gap
    let negative ← accept "-"
    let t ← peek
    unless t.text.front.isDigit || (!negative && (t.negativeCell || t.text == "true" || t.text == "false")) do
      syntaxError t "expected a scalar literal after '..'"
    let value := t.integerValue (← Parser.primary t t.text)
    return .unary gap (if negative then .unary next value else value)
  partial_fixpoint

  def Parser.postfix (first : Expr) : Parse Expr := do
    let mut lhs := first
    repeat
      let next ← peek
      if next.text == "." then
        discard take
        lhs ← Parser.selectMember lhs (← identifier) Parser.argument
      else if next.text == "[" then
        discard take
        let sub ← Parser.subscript expression <* expect "]"
        lhs := sub.select lhs next.toSite (← get).values?
      else break
    return lhs
  partial_fixpoint

  def Parser.operators (minimum : Nat) (lhs : Expr)
      (compared := false) : Parse Expr := do
    let op ← peek
    let membership := op.text == "in"
    let power := if membership then 4 else Parser.power op.text
    let compare := power == 4
    if power < minimum then pure lhs
    else if compare && compared then syntaxError op "comparison operators require explicit grouping"
    else
      takeKeyword
      let next ← if membership then Parser.membership op lhs
        else do pure (.binary op lhs (← expression (power+1)))
      Parser.operators minimum next compare
  partial_fixpoint

  def Parser.membership (op : Token) (lhs : Expr) : Parse Expr := do
    if Core.ByteLiterals.quoted (← peek).text then
      return .call {op with text := "in bytes"} #[lhs,.name (← take)]
    if ← accept "[" then
      let mut args := #[lhs]
      unless ← accept "]" do
        repeat
          checkMemberStart
          args := args.push (← expression 5)
          if ← accept "]" then break
          expect ","
      return .call {op with text := "in []"} args
    let low ← expression 5
    let inclusive ← accept "..="
    unless inclusive do expect ".."
    let high ← expression 5
    return .call {op with text := if inclusive then "in ..=" else "in .."} #[lhs,low,high]
  partial_fixpoint
end

end Vive.Surface
