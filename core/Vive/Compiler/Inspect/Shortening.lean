-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Operands

/-! Spelling candidates in the token columns of one function body line.
    The inspector re-admits each proposal before returning a suggestion. -/
namespace Vive.Compiler.Inspect

structure RangeEdit where
  start : Nat
  stop : Nat
  text : String

/-- Where the omitted inputs of one positional run come from. -/
private inductive Supply where
  | scope
  | fields (path : String) (locals : Bool)
  | literal (spelling : String)
  deriving BEq

private def Supply.spelling : Supply → String
  | .scope => ".."
  | .fields path locals => ".." ++ path ++ if locals then " .." else ""
  | .literal token => ".." ++ token

private def Supply.extend? (a b : Supply) : Option Supply :=
  match a, b with
  | .fields p _, .scope | .scope, .fields p _ => some (.fields p true)
  | .fields p _, .fields q _ => if p == q then some a else none
  | _, _ => if a == b then some a else none

/-- Try a scalar literal or a named place, including a converted field.
    Only rechecking the enclosing procedure can authorize the edit. -/
private def inputSource? (e : Surface.Expr) (name : String) : Option Supply := do
  if let .boolean _ b := e then return .literal (toString b)
  let (sign,atom) := match e with
    | .unary { text := "-", .. } v => ("-",v)
    | _ => ("",e)
  if let .literal token _ := atom then return .literal (sign ++ token.text)
  if let .name t := atom then
    if t.isDecimal then return .literal (sign ++ t.text)
  let arg := match e with | .call _ #[value] => value | _ => e
  let (.name root,tail) := Surface.Frame.fieldPath arg | none
  let path := root.text :: tail
  guard (path.getLast? == some name)
  if tail.isEmpty then return .scope
  return .fields (".".intercalate path.dropLast) false

/-- The same ranges can supply call inputs and tuples of local results. -/
private abbrev Operand := Nat × Nat × Surface.Expr

private def located (parse : Surface.Parse Surface.Expr) : Surface.Parse Operand := do
  let first ← Surface.peek
  let arg ← parse
  let c ← get
  let last := c.tokens[c.pos-1]!
  return (first.column - 1, last.endColumn - 1, arg)

private def bestRange? (args : Array Operand) (names : List String) (call : Bool) : Option RangeEdit := do
  guard (!args.any (fun (_,_,e) => Surface.Frame.rangeArgument e))
  let mut run : Option (Nat × Supply) := none
  let mut best := none
  let mut saved := 0
  for ((start,stop,arg),name) in args.toList.zip names do
    let some source := inputSource? arg name | run := none; continue
    if !call && source == .scope then run := none; continue
    let prior := run.bind fun (begin_,last) => (last.extend? source).map (begin_,·)
    let (begin_,joined) := prior.getD (start,source)
    run := some (begin_,joined)
    let convertedField := !call && (arg matches .call ..) && (source matches .fields ..)
    unless prior.isSome || convertedField do continue
    let text := joined.spelling
    let gain := stop - begin_ - text.length
    if gain > saved then
      best := some {start := begin_, stop, text}
      saved := gain
  best

private def inputRange? (tokens : Array Surface.Token) (fields : List String) : Option RangeEdit := do
  let left ← tokens.findIdx? (·.text == "(")
  let parser := Surface.Parser.arguments (located (Surface.Parser.argument true))
  let (args,_) ← (parser.finish {path:="",tokens,pos:=left+1,logicalFrame:=true}).toOption
  guard (args.size == fields.length || args.size + 1 == fields.length)
  bestRange? args (fields.drop (fields.length - args.size)) true

/-- A tuple uses the names on its left. Results at either exit can
    always share literals, even if a physical slot has several roles. -/
private def tupleRange? (tokens : Array Surface.Token) : Option RangeEdit := do
  let leaves := ["return","fail"].contains (← tokens[0]?).text
  let head ← if leaves then some 0 else tokens.findIdx? fun t => t.text == "=" || t.text == ":="
  let parser := Surface.Parser.commaList (located Surface.Frame.resultOperand)
  let (values,_) ← (parser.finish {path:="",tokens,pos:=head+1,logicalFrame:=true}).toOption
  let names := if leaves then List.replicate values.size "" else
    ((tokens.extract 0 head).toList.map (·.text)).filter (· != ",")
  guard (values.size == names.length)
  bestRange? values names false

/-- On a line with a total integer conversion, try an innermost
    application to a single place. Admission resolves type aliases. -/
private def bareRead? (row : String) (ts : Array Surface.Token) : Option RangeEdit := do
  let mut left? := none
  for i in [1:ts.size] do
    let t := ts[i]!
    if t.text == "(" then left? := some i
    if t.text != ")" then continue
    let some j := left? | continue
    left? := none
    let name := ts[j-1]!
    unless Identifier.valid name.text do continue
    let start := ts[j]!.column
    let path := ((row.drop start).take (t.column - 1 - start)).trim
    if (path.splitOn ".").all (fun n => Identifier.valid n) then
      return ⟨name.column-1, t.column, path⟩
  none

/-- Prefer an inferred type only when the new checked body is unchanged.
    Keeping the annotation can preserve a widening or a context for literals. -/
private def localEdits (row : String) (ts : Array Surface.Token) : List RangeEdit := Id.run do
  let some first := ts[0]? | return []
  if ts[1]?.any (·.text == ":") then
    let some bind := ts.findIdx? (·.text == ":=") | return []
    return [⟨first.endColumn - 1, ts[bind-1]!.endColumn - 1, ""⟩]
  unless first.text == "let" do return []
  let some name := ts[1]? | return []
  let some eq := ts.find? (·.text == "=") | return []
  let lhs := ((row.drop (name.column - 1)).take (eq.column - name.column)).trimRight
  let compact : RangeEdit := ⟨first.column - 1, eq.column, lhs ++ " :="⟩
  if ts[2]?.any (·.text == ":") then
    return [{compact with text := name.text ++ " :="},compact]
  return [compact]

private def unitStep? (ts : Array Surface.Token) (last op : Surface.Token) (rhs : Nat) : Option RangeEdit := do
  guard (op.text == "+" || op.text == "-")
  let one ← ts[rhs]?
  guard (one.text == "1" && ts[rhs+1]?.any fun t => t.text == "<eof>" || t.text == ";")
  return ⟨last.endColumn - 1, one.endColumn - 1, op.text ++ op.text⟩

/-- The outer operator delimits the repeated place on the right.
    Matching it immediately before the equals sign keeps an enclosing
    branch or loop intact, even when both share a line. -/
private def updateEdit? (ts : Array Surface.Token) : Option RangeEdit := do
  let eq ← ts.findIdx? (·.text == "=")
  let last ← ts[eq-1]?
  if (Surface.IntegerOp.parse? last.text).isSome then
    return ← unitStep? ts (← ts[eq-2]?) last (eq+1)
  let rhs := eq+1
  let (.binary op ..,_) ← ((Surface.expression 1).finish {path:="",tokens:=ts,pos:=rhs,logicalFrame:=true}).toOption | none
  guard (Surface.IntegerOp.parse? op.text).isSome
  let at_ ← ts.findIdx? (·.column == op.column)
  let width := at_ - rhs
  let place := fun i => (ts.extract i (i+width)).map (·.text)
  guard (width ≤ eq && place (eq-width) == place rhs)
  return (unitStep? ts last op (at_+1)).getD ⟨ts[eq]!.column-1, op.endColumn-1, op.text ++ "="⟩

def spellingEdits (row : String) (tokens : Array Surface.Token)
    (inputs? : Option (List String)) (conversion : Bool) : List RangeEdit :=
  let value := inputs?.bind (inputRange? tokens) <|> tupleRange? tokens <|> do
    guard conversion
    bareRead? row tokens
  value.toList ++ localEdits row tokens ++ (updateEdit? tokens).toList

end Vive.Compiler.Inspect
