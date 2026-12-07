-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Header
import Vive.Surface.Frame.Operands
import Vive.Surface.Frame.Projection
import Vive.Surface.Frame.Logical.Conditional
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

def eval (path : String) : Expr → Except String Int
  | .literal t n => checked path t.toSite n
  | .boolean _ b => pure (if b then 1 else 0)
  | .unary op x => do
    let n ← eval path x
    if op.text == "!" then return if n == 0 then 1 else 0
    if op.text == "-" then checked path op.toSite (-n)
    else failAt path op.toSite "S_SYNTAX" "expected a constant word operator"
  | .binary op lhs rhs => do
    let x ← eval path lhs
    if op.text == "&&" && x == 0 then return 0
    if op.text == "||" && x != 0 then return 1
    let y ← eval path rhs
    let .ok n := IntegerConstant.evaluate path op x y false
      | failAt path op.toSite "S_SYNTAX" s!"invalid static word operation: {x} {op.text} {y}"
    checked path op.toSite n
  | e => match endpoint? e with
    | some n => checked path e.site n
    | none => failAt path e.site "S_SYNTAX" "expected a constant word expression"
termination_by e => sizeOf e

/-- Parse every arm, evaluating only the selected path. -/
def value (path : String) (tokens : Array Token) (site : Site) (active := true) : Except String Int := do
  if tokens[0]?.any (·.text == "if") then
    let some yes := Logical.Conditional.boundary tokens ["then"] | failAt path site "S_SYNTAX" "expected then"
    let some no := Logical.Conditional.boundary tokens ["else"] | failAt path site "S_SYNTAX" "expected else"
    if parts : 1 < yes ∧ yes+1 < no ∧ no+1 < tokens.size then
      let test ← value path (tokens.extract 1 yes) tokens[1]!.toSite active
      let then_ ← value path (tokens.extract (yes+1) no) tokens[yes+1]!.toSite (active && test != 0)
      let else_ ← value path (tokens.extract (no+1) tokens.size) tokens[no+1]!.toSite (active && test == 0)
      return if test == 0 then else_ else then_
    failAt path site "S_SYNTAX" "expected a predicate and two conditional values"
  else
    let eof := (tokens.back?.map Token.toSite).getD site
    let parse := expression <* expect "<eof>"
    let (e,_) ← Pass.finish parse {path,tokens := tokens.push (eof.token "<eof>")}
    if active then eval path e else return 0
termination_by tokens.size
decreasing_by all_goals simp only [Array.size_extract]; omega

def binder := Family.parameter true <* expect "="

def lineEnd (tokens : Array Token) (line i : Nat) : Nat :=
  if h : i < tokens.size then
    if tokens[i].line == line && tokens[i].text != "<eof>" then lineEnd tokens line (i+1) else i
  else i
termination_by tokens.size-i

def atLine (path : String) (tokens : Array Token) (site : Site) (start : Nat) : Except String (Int × Nat) := do
  let stop := lineEnd tokens site.line start
  return (← value path (tokens.extract start stop) site,stop)

def read (path : String) (tokens : Array Token) (i : Nat) : Except String (String × String × Nat) := do
  let (key,c) ← Pass.finish binder {path,tokens,pos := i+2}
  let (n,stop) ← atLine path tokens tokens[i]!.toSite c.pos
  return (key,toString n,stop)

end Vive.Surface.Frame.StaticWord
