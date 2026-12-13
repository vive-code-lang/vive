-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeColumns.Cells
import Vive.Surface.Frame.CodeNames.Mask
import Vive.Surface.Frame.Conditions
import Vive.Surface.Frame.Family.Directive
import Vive.Surface.Frame.Family.Paths
import Vive.Surface.Frame.Family.Declarations
import Vive.Surface.Frame.Logical.CodeScope
import Vive.Surface.Frame.Logical.Inputs
import Vive.Surface.Frame.Logical.Rows
import Vive.Surface.Frame.Operands.Paths
import Vive.Surface.Frame.Scalar
import Vive.Surface.IntegerConstant

/-! Check an unsigned constant after applying the enclosing row bindings.
    Expressions use the logical precedence and constant arithmetic rules. -/
namespace Vive.Surface.Frame.StaticWord

def otherwise (path : String) (site : Site) : Option Bool → Except String Bool
  | some taken => .ok (!taken)
  | none => failAt path site "S_SYNTAX" "static else needs a preceding static if at the same indentation"

def checked (path : String) (site : Site) (v : Int) : Except String Int :=
  if 0 ≤ v && v < UInt64.size then .ok v
  else failAt path site "S_SYNTAX" "static value is outside word"

/-- At expansion time a type can come from an enclosing row. Only
    built-in scalar names are available before declaration resolution. -/
def endpoint? (e : Expr) : Option Int := do
  let .field owner key := e | none
  let (.name root,fields) := fieldPath owner | none
  let ty := ".".intercalate (root.text :: fields)
  let .integer n ← scalarMember? Core.TypeExpr.builtinAtom ty (← NumericMember.named? key.text) | none
  return n

/-- Literal metadata is constant in both static and runtime expressions. -/
def constantProperty (e : Expr) : Core.Result Int := do
  if let some n := endpoint? e then return n
  if let .field owner key := e then
    if let some n ← byteLiteralProperty? owner key.text then return .ofNat n
  throw "expected a constant word expression"

/-- A bare family name can refer to an imported declaration. Defer
    loading its members until the expression selects this operand. -/
def lengthName? : Expr → Option String
  | .field (.name t) key => if key.text == "len" && Identifier.valid t.text then some t.text else none
  | _ => none

def property (books : DeclarationFamily.BookSource) (e : Expr) : Core.Result Int := do
  let some name := lengthName? e | constantProperty e
  let codes ← books.get
  let some group := codes.group? name | throw (Codes.unknownFamily name)
  return .ofNat group.members.size

def includes (op : String) : List Int → Option Bool
  | [] => none
  | x :: rest =>
    if op == "in []" then some (rest.contains x)
    else match inclusiveRange? op, rest with
    | some inclusive, [lo,hi] => some (lo ≤ x && (if inclusive then x ≤ hi else x < hi))
    | _, _ => none

/-- A conditional evaluates just one arm. A set or interval checks
    all the supplied words, even if an earlier member already matched. -/
def applyWord (path : String) (op : Token) (n : Nat) (arg : Fin n → Except String Int) :
    Except String Int := do
  if h : op.text = "if word" ∧ n = 3 then
    let x ← arg ⟨0,by omega⟩
    if x == 0 then arg ⟨2,by omega⟩ else arg ⟨1,by omega⟩
  else
    let xs ← (List.finRange n).mapM arg
    let some included := includes op.text xs | failAt path op.toSite "S_SYNTAX" "expected a constant word expression"
    return if included then 1 else 0

/-- Evaluate the value of a conditional member without evaluating the
    lexical member name as an expression. -/
def callOperand (op : Token) (e : Expr) : Expr :=
  if op.text == "maskof" then (namedArgument? e).elim e Prod.snd else e

theorem operand_size (op : Token) (e : Expr) : sizeOf (callOperand op e) ≤ sizeOf e := by
  unfold callOperand
  split
  · unfold namedArgument?
    split
    · split <;> simp <;> omega
    · simp
  · exact Nat.le_refl _

def memberMask (path family : String) (op : Token) (group : CodeGroup)
    (item : Expr) (value : Unit → Except String Int) : Except String Nat := do
  let some (key,test) := CodeMask.member? item | failAt path op.toSite "S_SYNTAX" "expected a member name in maskof"
  let bit ← Logical.CodeScope.atPath path ((group.value family key.text true).mapError (key.toSite,·))
  if test.isSome then
    if (← value ()) == 0 then return 0
  return bit

def applyMask (books : DeclarationFamily.BookSource) (path : String) (op : Token) (args : Array Expr)
    (arg : Fin args.size → Except String Int) : Except String Int := do
  let some book := args[0]?.bind Expr.bareName? | failAt path op.toSite "S_SYNTAX" "maskof expects a code family"
  let codes ← Logical.CodeScope.atPath path (books.get.mapError (book.toSite,·))
  let some group := codes.group? book.text | failAt path book.toSite "S_SYNTAX" (Codes.unknownFamily book.text)
  let bits ← if args.size == 1 then
    Logical.CodeScope.atPath path ((CodeMask.whole group book.text).mapError (book.toSite,·))
  else
    (List.finRange args.size).tail.foldlM (fun mask i => do
      return mask ||| (← memberMask path book.text op group args[i.val] (fun _ => arg i))) 0
  return .ofNat bits

def applyCall (books : DeclarationFamily.BookSource) (path : String) (op : Token) (args : Array Expr)
    (arg : Fin args.size → Except String Int) : Except String Int :=
  if op.text == "maskof" then applyMask books path op args arg
  else applyWord path op args.size arg

def eval (books : DeclarationFamily.BookSource) (path : String) : Expr → Except String Int
  | .literal t n => checked path t.toSite n
  | .boolean _ b => pure (if b then 1 else 0)
  | .unary op x => do
    let n ← eval books path x
    if op.text == "!" then return if n == 0 then 1 else 0
    if op.text == "~" then return (UInt64.size : Int) - 1 - n
    if op.text == "-" then checked path op.toSite (-n)
    else failAt path op.toSite "S_SYNTAX" "expected a constant word operator"
  | .binary op lhs rhs => do
    let x ← eval books path lhs
    if op.text == "&&" && x == 0 then return 0
    if op.text == "||" && x != 0 then return 1
    let y ← eval books path rhs
    let .ok n := IntegerConstant.evaluate path op x y false
      | failAt path op.toSite "S_SYNTAX" s!"invalid static word operation: {x} {op.text} {y}"
    checked path op.toSite n
  | .call op args => applyCall books path op args (fun i => eval books path (callOperand op args[i.val]))
  | e => match property books e with
    | .ok n => checked path e.site n
    | .error msg => failAt path e.site "S_SYNTAX" msg
termination_by e => sizeOf e
decreasing_by
  all_goals first
    | decreasing_tactic
    | exact Nat.lt_of_le_of_lt (operand_size ..) (Nat.lt_of_lt_of_le
        (Array.sizeOf_lt_of_mem (Array.getElem_mem (xs:=args) i.isLt)) (by simp))

/-- Only a mask call can contain positional columns in a static word. -/
def arguments (ts : Array Token) :=
  if ts.any (·.text == "maskof") then Logical.markedInputs ts else ts

structure Constant where
  number : Int
  boolean : Bool

def Constant.spelling (v : Constant) : String :=
  if v.boolean then toString (v.number != 0) else toString v.number

def expectedBool (path : String) (at_ : Site) : Except String α :=
  failAt path at_ "S_SYNTAX" "Expected a bool condition. Compare an integer with zero using != 0 or == 0."

def Constant.condition (v : Constant) (path : String) (at_ : Site) : Except String Bool :=
  if v.boolean then pure (v.number != 0) else expectedBool path at_

/-- Check both arms without evaluating either. Numeric operations in an
    unselected arm cannot refuse. Named operands supply mask conditions. -/
def isBoolean : Expr → Except Site Bool
  | .boolean .. => pure true
  | .unary op x => do
    let b ← isBoolean x
    if op.text == "!" && !b then throw x.site
    return op.text == "!"
  | e@(.binary op x y) => do
    let a ← isBoolean x
    let b ← isBoolean y
    if op.text == "&&" || op.text == "||" then
      unless a do throw x.site
      unless b do throw y.site
    if op.text == ":" && !b then throw y.site
    return predicateSyntax e || (op.text == "^" && a && b)
  | .call t args => do
    let types ← args.attach.mapM fun arg => isBoolean arg.val
    if t.text == "if word" then
      unless types[0]! do throw args[0]!.site
      return types[1]! && types[2]!
    return membership t.text
  | _ => pure false
termination_by e => sizeOf e
decreasing_by
  all_goals first | decreasing_tactic | have := Array.sizeOf_lt_of_mem arg.property; simp_wf; omega

/-- Read the same expression grammar used for a logical procedure. -/
def value (books : DeclarationFamily.BookSource) (path : String) (tokens : Array Token) (site : Site) : Except String Constant := do
  let eof := (tokens.back?.map Token.toSite).getD site
  let (e,_) ← Pass.finish (expression <* expect "<eof>")
    {path,tokens := (arguments tokens).push (eof.token "<eof>"), logicalFrame := true}
  match isBoolean e with
  | .ok b => return ⟨← eval books path e,b⟩
  | .error at_ => expectedBool path at_

def column (codes : Codes) (group : CodeGroup) (table : String) (index : Nat) : Except String String := do
  let some attrs := group.attributes | throw s!"missing column '{table}'"
  let d ← CodeColumns.readRow attrs table index
  let row := d.body[1]!
  let fields ← CodeColumns.columns d id
  let some (⟨field,.unsigned width⟩,j) := fields.zipIdx.find? (·.1.name == table)
    | throw s!"expected an unsigned code column, got '{table}'"
  let some raw := row.words[j+1]? | throw s!"missing cell in '{table}'"
  CodeColumns.cell (attrs.scope codes) row ⟨field,.unsigned width⟩ raw

def prepare (path : String) (ts : Array Token) (site : Site) : Except String (Array Token) :=
  if ts.any (·.text == "in") then
    (Logical.CodeScope.prepare path (ts.push (site.token "<eof>")) 0 []).map Array.pop
  else .ok ts

/-- Resolve names with the same reader as a runtime expression.
    Qualified reads and selected family lengths use the enclosing vocabulary. -/
def named (books : DeclarationFamily.BookSource) (path : String) (ts : Array Token) (site : Site) :
    Except String Constant := do
  let ts ← prepare path (selectOperands ts) site
  unless ts.any (·.text.contains ':') do return ← value books path ts site
  let codes ← Logical.CodeScope.atPath path (books.get.mapError fun msg => (site,msg))
  let words ← codes.resolveWith path ts (some (column codes))
  value books path words site

def binder (path : String) (ts : Array Token) (i : Nat) :=
  let (pos,marker) := FamilyDirective.bindingHead ts i
  Pass.finish (Family.parameter true <* expect marker) {path,tokens:=ts,pos}

def lineEnd (tokens : Array Token) (line i : Nat) :=
  (Logical.Rows.scan tokens line false i false (fun j => tokens[j]!.text != "<eof>")).1

def atLine (books : DeclarationFamily.BookSource) (path : String) (tokens : Array Token) (site : Site) (start : Nat) : Except String (Constant × Nat) := do
  let stop := lineEnd tokens site.line start
  return (← named books path (tokens.extract start stop) site,stop)

/-- A whole `nameof` initializer supplies a code member's spelling. -/
def nameOf? (ts : Array Token) : Option (Token × Nat) := do
  guard (ts[0]?.any (·.text == "nameof") && ts[1]?.any (·.text == "(") && ts.back?.any (·.text == ")"))
  let family ← ts[2]?
  guard (Identifier.valid family.text)
  let comma := ts[3]?.any (·.text == ",")
  guard (comma || !Template.adjacent ts 2)
  return (family,if comma then 4 else 3)

def computed (books : DeclarationFamily.BookSource) (path : String) (ts : Array Token) (site : Site) :
    Except String String := do
  let some (family,start) := nameOf? ts | return (← named books path ts site).spelling
  let n := (← named books path (ts.extract start (ts.size-1)) site).number
  let codes ← Logical.CodeScope.atPath path (books.get.mapError fun msg => (site,msg))
  let some g := codes.group? family.text | failAt path family.toSite "S_SYNTAX" (Codes.unknownFamily family.text)
  let some spelling := g.spelling? (toString n)
    | failAt path family.toSite "S_SYNTAX" s!"no member of '{family.text}' has value {n}"
  return spelling

/-- Preserve the token spelling, including escapes, at every substituted
    use. An unused binding still checks the literal. -/
def initializer (books : DeclarationFamily.BookSource) (path : String) (ts : Array Token) (site : Site) :
    Except String String :=
  if ts.size == 1 && Core.ByteLiterals.quoted ts[0]!.text then
    match Core.ByteLiterals.decode ts[0]!.text with
    | .ok _ => .ok ts[0]!.text
    | .error msg => failAt path ts[0]!.toSite "S_SYNTAX" msg
  else computed books path ts site

def read (books : DeclarationFamily.BookSource) (path : String) (tokens : Array Token) (i : Nat) : Except String (String × String × Nat) := do
  let (key,c) ← binder path tokens i
  let stop := lineEnd tokens tokens[i]!.line c.pos
  let val ← initializer books path (tokens.extract c.pos stop) tokens[i]!.toSite
  return (key,val,stop)

end Vive.Surface.Frame.StaticWord
