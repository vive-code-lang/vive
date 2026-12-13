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
import Vive.Surface.Frame.Numeric
import Vive.Surface.Frame.Operands.Paths
import Vive.Surface.Frame.Scalar
import Vive.Surface.IntegerConstant

/-! Resolve scalar widths after row substitution. Keep a conversion's
    integer type when its value passes through another row. -/
namespace Vive.Surface.Frame.StaticWord

def otherwise (path : String) (site : Site) : Option Bool → Except String Bool
  | some taken => .ok (!taken)
  | none => failAt path site "S_SYNTAX" "static else needs a preceding static if at the same indentation"

def checked (path : String) (site : Site) (v : Int) : Except String Int :=
  if 0 ≤ v && v < UInt64.size then .ok v
  else failAt path site "S_SYNTAX" "static value is outside word"

/-- The logical parser exposes integer endpoints as ordinary literals.
    Leave a floating endpoint available for a subsequent raw bit selector. -/
def scalarEndpoint? (ty : String) (key : NumericMember) :=
  (scalarMember? Core.TypeExpr.builtinAtom ty key).filter (fun value => value matches .integer ..)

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
def lengthName? : Expr → Option Token
  | .field base key => if key.text == "len" then catalogName? base else none
  | _ => none

def property (books : DeclarationFamily.BookSource) (e : Expr) : Core.Result Int := do
  let some name := lengthName? e | constantProperty e
  let codes ← books.get
  let some group := codes.groupAt? name | throw (Codes.unknownFamily name.text)
  return .ofNat group.members.size

/-- A literal expression can still receive a width from its enclosing
    operation. A conversion fixes the width at its own boundary. -/
inductive Hint where
  | literal (negative : Bool)
  | fixed (name : String) (rep : Core.IntRep)
  | conflict (left right : String)

def Hint.join : Hint → Hint → Hint
  | .literal p, .literal q => .literal (p || q)
  | .literal _, h | h, .literal _ => h
  | left@(.fixed a _), right@(.fixed b _) =>
    let shapes : RecordShapes := {}
    if a == b || (shapes.widening? b a).isSome then left
    else if (shapes.widening? a b).isSome then right
    else .conflict a b
  | h@(.conflict ..), _ | _, h@(.conflict ..) => h

def unaryHint (op : Token) (x : Expr) (h : Hint) : Hint :=
  if negativeAtom (.unary op x) then .literal true else if op.text == "!" then .literal false else h

def dataHint (op : Token) (a b : Hint) :=
  if (IntegerOp.shift? op.text).isSome then a else a.join b

def callHint (op : Token) (n : Nat) (arg : Fin n → Hint) : Hint :=
  if h : op.text = "if word" ∧ n = 3 then (arg ⟨1,by omega⟩).join (arg ⟨2,by omega⟩)
  else if h : extremum op.text ∧ n = 2 then (arg ⟨0,by omega⟩).join (arg ⟨1,by omega⟩)
  else (integer? op.text).elim (.literal false) (.fixed op.text)

def Hint.resolve (path : String) (op : Token) (context : Option Core.IntRep) : Hint → Except String Core.IntRep
  | .literal signed => pure (context.getD ⟨signed,.u64⟩)
  | .fixed _ r => pure r
  | .conflict x y => failAt path op.toSite "S_SYNTAX" s!"convert {x} and {y} to a common integer type"

def typeName (r : Core.IntRep) := if r == ⟨false,.u64⟩ then "word" else r.spelling

def Hint.rep : Hint → Core.IntRep
  | .fixed _ r => r
  | .literal signed => ⟨signed,.u64⟩
  | .conflict .. => ⟨false,.u64⟩

def Hint.type : Hint → String
  | .fixed name _ => name
  | h => typeName h.rep

/-- An interval supplies a peer to untyped arithmetic. A set checks
    completed values in the subject's signed representation or as words. -/
def inputHint (op : Token) (args : Array Expr) (arg : Fin args.size → Hint) (result : Hint) : Hint := Id.run do
  if h : op.text = "in []" ∧ 0 < args.size then
    let r := (arg ⟨0,h.2⟩).rep
    return if r.signed then .fixed r.spelling r else .fixed "word" ⟨false,.u64⟩
  if (inclusiveRange? op.text).isSome then
    let hints := Array.ofFn arg
    let shapes : RecordShapes := {}
    let some peer := shapes.intervalPeer? args (hints.map Hint.type)
      | return .fixed "word" ⟨false,.u64⟩
    let context := Hint.fixed peer ((integer? peer).getD ⟨false,.u64⟩)
    let subject := match hints[0]? with
      | some h@(.fixed ..) => h
      | _ => context
    for h in hints.push context do
      if let conflict@(.conflict ..) := subject.join h then return conflict
    return context
  return result

def checkRep (path : String) (site : Site) (r : Core.IntRep) (n : Int) : Except String Int :=
  if r == ⟨false,.u64⟩ then checked path site n
  else if r.lower ≤ n && n ≤ r.upper then .ok n
  else failAt path site "S_SYNTAX" s!"static value is outside {typeName r}"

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
  if let some r := integer? op.text then
    if h : n = 1 then checkRep path op.toSite r (← arg ⟨0,by omega⟩)
    else failAt path op.toSite "S_SYNTAX" "integer conversion expects one argument"
  else if h : op.text = "if word" ∧ n = 3 then
    let x ← arg ⟨0,by omega⟩
    if x == 0 then arg ⟨2,by omega⟩ else arg ⟨1,by omega⟩
  else if extremum op.text then
    if h : n = 2 then
      let a ← arg ⟨0,by omega⟩
      let b ← arg ⟨1,by omega⟩
      return if op.text == "min" then min a b else max a b
    else failAt path op.toSite "S_SYNTAX" "min and max require at least two operands"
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
  let some book := args[0]?.bind catalogName? | failAt path op.toSite "S_SYNTAX" "maskof expects a code family"
  let codes ← Logical.CodeScope.atPath path (books.get.mapError (book.toSite,·))
  let some group := codes.groupAt? book | failAt path book.toSite "S_SYNTAX" (Codes.unknownFamily book.text)
  let bits ← if args.size == 1 then
    Logical.CodeScope.atPath path ((CodeMask.whole group book.text).mapError (book.toSite,·))
  else
    (List.finRange args.size).tail.foldlM (fun mask i => do
      return mask ||| (← memberMask path book.text op group args[i.val] (fun _ => arg i))) 0
  return .ofNat bits

def byteMember (path : String) (x : Int) (e : Expr) : Except String Int := do
  let .name t := e | failAt path e.site "S_SYNTAX" "expected a byte literal"
  match Core.ByteLiterals.decode t.text with
  | .error msg => failAt path t.toSite "S_SYNTAX" msg
  | .ok bytes => return if bytes.any (fun b => (b.toNat : Int) == x) then 1 else 0

def applyCall (books : DeclarationFamily.BookSource) (path : String) (op : Token) (args : Array Expr)
    (arg : Fin args.size → Except String Int) : Except String Int :=
  if op.text == "maskof" then applyMask books path op args arg
  else if h : op.text = "in bytes" ∧ args.size = 2 then do
    byteMember path (← arg ⟨0, by omega⟩) args[1]
  else applyWord path op args.size arg

def callContext (op : Token) (rep : Core.IntRep) (i : Nat) : Option Core.IntRep :=
  if (inclusiveRange? op.text).isSome || extremum op.text || (op.text == "if word" && i != 0) then some rep else integer? op.text

def memberLimit (path : String) (op : Token) (e : Expr) (r : Core.IntRep) (value : Except String Int) :=
  if op.text == "in []" then value >>= checkRep path e.site r else value

/-- Determine operand widths once, then evaluate only selected paths. -/
structure Plan where
  hint : Hint
  run : Option Core.IntRep → Except String Int

def unary (path : String) (op : Token) (x : Expr) (arg : Plan) : Plan :=
  let h := unaryHint op x arg.hint
  ⟨h,fun ctx => do
    let r ← h.resolve path op ctx
    let n ← arg.run (if op.text == "!" || negativeAtom (.unary op x) then none else some r)
    if op.text == "!" then return if n == 0 then 1 else 0
    if op.text == "~" then return (if r.signed then -1 else r.upper) - n
    if op.text == "-" then checkRep path op.toSite r (-n)
    else failAt path op.toSite "S_SYNTAX" "expected a constant word operator"⟩

def calculate (path : String) (op : Token) (a b : Plan) (r : Core.IntRep) : Except String Int := do
  let x ← a.run (some r)
  if op.text == "&&" && x == 0 then return 0
  if op.text == "||" && x != 0 then return 1
  let y ← b.run (if (IntegerOp.shift? op.text).isSome then none else some r)
  match IntegerConstant.evaluate path op x y r.signed r.width with
  | .ok n => checkRep path op.toSite r n
  | .error _ => failAt path op.toSite "S_SYNTAX" s!"invalid static {typeName r} operation: {x} {op.text} {y}"

def binary (path : String) (op : Token) (a b : Plan) : Plan :=
  let data := dataHint op a.hint b.hint
  let numeric := (IntegerOp.parse? op.text).isSome
  let result := if numeric then data else Hint.literal false
  ⟨result, fun ctx => data.resolve path op (if numeric then ctx else none) >>= calculate path op a b⟩

def call (books : DeclarationFamily.BookSource) (path : String) (op : Token) (args : Array Expr)
    (children : Fin args.size → Plan) : Plan :=
  let inputs := Vector.ofFn children
  let hints := fun i => (inputs.get i).hint
  let h := callHint op args.size hints
  ⟨h,fun ctx => do
    let r ← (inputHint op args hints h).resolve path op ctx
    applyCall books path op args fun i => memberLimit path op args[i.val] r ((inputs.get i).run (callContext op r i))⟩

def plan (books : DeclarationFamily.BookSource) (path : String) : Expr → Plan
  | .literal t n => ⟨.literal false, fun ctx => checkRep path t.toSite (ctx.getD ⟨false,.u64⟩) n⟩
  | .boolean _ b => ⟨.literal false, fun _ => pure (if b then 1 else 0)⟩
  | .unary op x => unary path op x (plan books path x)
  | .binary op lhs rhs => binary path op (plan books path lhs) (plan books path rhs)
  | .call op args => call books path op args fun i => plan books path (callOperand op args[i.val])
  | e => ⟨.literal ((endpoint? e).any (· < 0)), fun ctx => match property books e with
    | .ok n => checkRep path e.site (ctx.getD ⟨n < 0,.u64⟩) n
    | .error msg => failAt path e.site "S_SYNTAX" msg⟩
termination_by e => sizeOf e
decreasing_by
  all_goals first
    | decreasing_tactic
    | exact Nat.lt_of_le_of_lt (operand_size ..) (Nat.lt_of_lt_of_le
        (Array.sizeOf_lt_of_mem (Array.getElem_mem (xs:=args) i.isLt)) (by simp))

def eval (path : String) (site : Site) (p : Plan) : Except String Int := do
  checkRep path site p.hint.rep (← p.run none)

/-- Read grouped arguments in calls that can take several operands. -/
def arguments (ts : Array Token) :=
  if ts.any (fun t => t.text == "maskof" || extremum t.text) then Logical.markedInputs ts else ts

structure Constant where
  number : Int
  boolean : Bool
  hint : Hint

def Constant.spelling (v : Constant) : String :=
  if v.boolean then toString (v.number != 0)
  else
    let digits := toString v.number
    match v.hint with
    | .fixed name rep =>
      let ty := if name == "word" then "word" else rep.spelling
      "(" ++ ty ++ "(" ++ digits ++ "))"
    | _ => if v.number < 0 then "(" ++ digits ++ ")" else digits

def expectedBool (path : String) (at_ : Site) : Except String α :=
  failAt path at_ "S_SYNTAX" "Expected a bool condition. Compare an integer with zero using != 0 or == 0."

def Constant.condition (v : Constant) (path : String) (at_ : Site) : Except String Bool :=
  if v.boolean then pure (v.number != 0) else expectedBool path at_

/-- Check both arms without evaluating either. Numeric operations in an
    unselected arm cannot refuse. After lexical resolution a closed
    expression cannot reinterpret a place as a type or family name. -/
def isBoolean (e : Expr) (closed := false) : Except Site Bool :=
  match e with
  | .boolean .. => pure true
  | .literal .. => pure false
  | .name t | .field (.name t) _ =>
    if closed && !Core.ByteLiterals.quoted t.text then throw e.site else pure false
  | .unary op x => do
    let b ← isBoolean x closed
    if op.text == "!" && !b then throw x.site
    return op.text == "!"
  | e@(.binary op x y) => do
    let a ← isBoolean x closed
    let b ← isBoolean y closed
    if op.text == "&&" || op.text == "||" then
      unless a do throw x.site
      unless b do throw y.site
    if op.text == ":" && !b then throw y.site
    return predicateSyntax e || (op.text == "^" && a && b)
  | .call t args => do
    let types ← args.attach.mapM fun arg => isBoolean arg.val closed
    if t.text == "if word" then
      unless types[0]! do throw args[0]!.site
      return types[1]! && types[2]!
    if membership t.text then return true
    if closed && (integer? t.text).isNone && !((t.role matches .numeric) && extremum t.text) then throw t.toSite
    return false
  | _ => if closed then throw e.site else pure false
termination_by sizeOf e
decreasing_by
  all_goals first | decreasing_tactic | have := Array.sizeOf_lt_of_mem arg.property; simp_wf; omega

/-- The caller has already resolved lexical names. A set element has
    the same value regardless of the subject's width. -/
def setMember (path : String) (e : Expr) : Except String Int := do
  match e with
  | .literal t n =>
    if n ≥ UInt64.size then failAt path t.toSite "S_SYNTAX" "integer does not fit in a word"
    return n
  | .unary {text := "-", ..} (.literal _ n) => return -(n : Int)
  | _ =>
    if let .error site := isBoolean e true then
      failAt path site "S_SYNTAX" "expected a literal set member or a constant integer expression"
    eval path e.site (plan (.pure (.ok {})) path e)

/-- Procedures are absent during expansion. Resolve the integer operators
    here. Runtime set members arrive with their lexical bindings intact. -/
def selections : Expr → Expr
  | .unary op e => .unary op (selections e)
  | .binary op x y => .binary op (selections x) (selections y)
  | .call t args =>
    let xs := args.attach.map fun a => selections a.val
    if extremum t.text then extremumCall t xs else .call t xs
  | e => e
decreasing_by
  all_goals first | decreasing_tactic | have := Array.sizeOf_lt_of_mem a.property; simp_wf; omega

/-- Read the same expression grammar used for a logical procedure. -/
def value (books : DeclarationFamily.BookSource) (path : String) (tokens : Array Token) (site : Site) : Except String Constant := do
  let eof := (tokens.back?.map Token.toSite).getD site
  let (e,_) ← Pass.finish (expression <* expect "<eof>")
    {path,tokens := (arguments tokens).push (eof.token "<eof>"), scalarEndpoint?}
  let e := selections e
  match isBoolean e with
  | .ok b =>
    let p := plan books path e
    return ⟨← eval path e.site p,b,p.hint⟩
  | .error at_ => expectedBool path at_

def column (codes : Codes) (group : CodeGroup) (table : String) (index : Nat) : Except String String := do
  let some attrs := group.attributes | throw s!"missing column '{table}'"
  let d ← CodeColumns.readRow attrs table index
  let row := d.body[1]!
  let fields ← CodeColumns.columns d id
  let some (⟨field,token,.unsigned width⟩,j) := fields.zipIdx.find? (·.1.name == table)
    | throw s!"expected an unsigned code column, got '{table}'"
  let some raw := row.words[j+1]? | throw s!"missing cell in '{table}'"
  CodeColumns.cell (attrs.scope codes) row ⟨field,token,.unsigned width⟩ raw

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
  Pass.finish (Family.parameter true <* expect ":=") {path,tokens:=ts,pos:=i+1}

def lineEnd (tokens : Array Token) (line i : Nat) :=
  (Logical.Rows.scan tokens line false i false (fun j => tokens[j]!.text != "<eof>")).1

def atLine (books : DeclarationFamily.BookSource) (path : String) (tokens : Array Token) (site : Site) (start : Nat) : Except String (Constant × Nat) := do
  let stop := lineEnd tokens site.line start
  return (← named books path (tokens.extract start stop) site,stop)

/-- A whole `nameof` initializer supplies a code member's spelling. -/
def nameOf? (ts : Array Token) : Option (Token × Nat) := do
  guard (ts[0]?.any (·.text == "nameof") && ts[1]?.any (·.text == "(") && ts.back?.any (·.text == ")"))
  let (family,c) ← (Pass.finish reference {path := "",tokens := ts,pos := 2}).toOption
  let comma := ts[c.pos]?.any (·.text == ",")
  guard (comma || !Template.adjacent ts (c.pos-1))
  return (family,if comma then c.pos+1 else c.pos)

def computed (books : DeclarationFamily.BookSource) (path : String) (ts : Array Token) (site : Site) :
    Except String String := do
  let some (family,start) := nameOf? ts | return (← named books path ts site).spelling
  let n := (← named books path (ts.extract start (ts.size-1)) site).number
  let codes ← Logical.CodeScope.atPath path (books.get.mapError fun msg => (site,msg))
  let some g := codes.groupAt? family | failAt path family.toSite "S_SYNTAX" (Codes.unknownFamily family.text)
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
