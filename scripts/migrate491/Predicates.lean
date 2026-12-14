-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.Surface.Frame.Conditions

/-! The draft checks conditions in three scopes. A declaration selector
    uses original rows, a procedure uses expanded rows, and an expression
    supplied by a fragment caller may contain tests of its own. -/
namespace Vive.Surface.Frame.Predicates

private def coord (s : Site) := (s.line, s.column)

private partial def sites (e : Expr) : List (Nat × Nat) :=
  coord e.site :: match e with
  | .unary _ x | .propagate _ x | .field x _ => sites x
  | .binary _ x y | .index x _ y => sites x ++ sites y
  | .window x _ y z => sites x ++ sites y ++ sites z
  | .call _ xs => xs.toList.flatMap sites
  | _ => []

/-- Choices and XOR acquire a Boolean result when both values are
    Boolean. A leaf already declared bool keeps its draft storage. -/
def boolean [Monad m] (leaf : Expr → m Bool) (e : Expr) (includeLeaf := true) : m Bool :=
  match e with
  | .call {text := "if word", ..} ⟨[_,a,b]⟩ | .binary {text := "^", ..} a b => do
    if ← boolean leaf a then boolean leaf b else pure false
  | _ => if predicateSyntax e || (e matches .boolean ..) then pure true
         else if includeLeaf then leaf e else pure false

/-- The consuming operator owns a nested test. The same argument can also
    supply an integer somewhere else in the fragment. -/
def report (c : Cursor) (kind : String) (e : Expr) (parent : Option Site := none)
    (raw : Option Nat := none) : Expr :=
  let points := match c.expressionSpans[coord e.site]? with
    | some (a,b) => [coord a.toSite,coord b.toSite]
    | none => sites e
  let points := points.map fun (line,col) => (line + raw.getD 0,col)
  let at_ := Lean.toJson (c.path,coord (parent.getD e.site))
  let site := if raw.isSome then Lean.Json.str c.path
    else if parent.isSome then Lean.Json.mkObj [("argument",at_)] else at_
  let name := if raw.isSome then "conditions_raw" else "conditions"
  let data := Lean.Json.arr #[.str kind,.str c.path,Lean.toJson points,Lean.toJson (parent.map coord)]
  dbg_trace ("VIVE491 " ++ (Lean.Json.arr #[.str name,site,data]).compress)
  e

def grouped (c : Cursor) (e : Expr) (raw : Option Nat := none) : Expr :=
  match e with
  | .binary t .. => if (comparison? t.text).isSome then report c "group" e (some e.site) raw else e
  | .call t _ => if membership t.text then report c "group" e (some e.site) raw else e
  | _ => e

partial def constant (c : Cursor) (raw : Option Nat) (role : String) (e : Expr)
    (parent : Option Site := none) : Expr :=
  let bit := Id.run (boolean (fun _ => pure false) e)
  let e := if role == "group" then grouped c e raw
    else if role == "test" && !bit then report c role e parent raw
    -- Draft constants substituted digits, including inside generated identifiers.
    else if role == "" && bit then
      match e with
      | .binary {text := "^", ..} .. | .call {text := "if word", ..} _ => e
      | _ => report c "staticDigit" e parent raw
    else e
  let child := fun kind x =>
    constant c raw (if kind == "" && role != "" && bit then "group" else kind) x (some e.site)
  match e with
  | .unary op x => .unary op (child (if op.text == "!" then "test" else "") x)
  | .binary op x y =>
    let kind := if op.text == "&&" || op.text == "||" then "test"
      else if (comparison? op.text).isSome then "group" else ""
    .binary op (child kind x) (child (if op.text == ":" then "test" else kind) y)
  | .call t xs =>
    .call t (xs.mapIdx fun i x => child (if t.text == "if word" && i == 0 then "test" else "") x)
  | _ => e

end Vive.Surface.Frame.Predicates
