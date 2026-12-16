-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Parser
import Vive.C.Scalar.Ordered.Formula

/-!
# Counted loop preheaders

Read the ordered conjunction after the opening `if (`. Its middle
term assigns the local lap count, by a conditional subtraction or a
runtime call with a pointer to the same local. Conditions on either
side are evaluated in their original order. The body reader receives
the tokens after the closing parenthesis.
-/
namespace Vive.C.Scalar.Ordered
open Core.IR (WordRelation)

deriving instance Repr for WordRelation

def preamble : Tokens → Option Tokens
  | .symbol "{" :: .name "uint64_t" :: .name "laps" :: .symbol ";" :: .name "if" :: .symbol "(" :: ts => some ts
  | _ => none

structure CountParams where
  down : Bool
  step : UInt64
  negativePhase : Bool
  phase : UInt64
  relation : WordRelation
  post : Bool
  deriving Repr, DecidableEq

inductive Count where
  | inline (hi lo : Expr)
  | runtime (start limit : Expr) (params : CountParams)
  deriving Repr, DecidableEq

structure Guard where
  before : List Expr
  count : Count
  after : List Expr
  deriving Repr, DecidableEq

def distance (hi lo : Expr) :=
  Expr.cond (.binary .gt hi lo) (.binary .sub hi lo) (.literal .int 0)

def Count.term? : Count → Option Expr
  | .inline hi lo => some (distance hi lo)
  | .runtime .. => none

def checks (fallback : String) (tests : List Expr) :=
  tests.map fun e => Action.branch (.unary .logicalNot e) fallback

def CountParams.forward (inclusive : Bool) (step : UInt64) : CountParams :=
  ⟨false,step,false,0,(Forward.cmp inclusive).edge true,false⟩

def CountParams.forward? (p : CountParams) : Option Bool :=
  let inclusive := p.relation == .atMost
  if p = .forward inclusive p.step ∧ p.step ≠ 0 then some inclusive else none

structure Forward.Spec where
  start : Expr
  limit : Expr
  inclusive : Bool
  step : UInt64
  deriving DecidableEq, Repr

def Forward.Spec.cmp (f : Forward.Spec) := Forward.cmp f.inclusive

def Count.forward? : Count → Option Forward.Spec
  | .inline hi lo => some ⟨lo,hi,false,1⟩
  | .runtime start limit p => do return ⟨start,limit,← p.forward?,p.step⟩

def Count.actions? (c : Count) (laps : Object) (fallback : String) : Option (List Action) :=
  match c with
  | .inline hi lo => some [.assign laps (distance hi lo)]
  | .runtime start limit p => do return Forward.actions (← p.forward?) start limit p.step laps fallback

def Guard.actions? (g : Guard) (laps : Object) (fallback : String) : Option (List Action) := do
  let count ← g.count.actions? laps fallback
  return checks fallback g.before ++ count ++ checks fallback g.after

private def boolean : String → Option Bool
  | "true" => some true
  | "false" => some false
  | _ => none

def relation : String → Option WordRelation
  | "VV_LOOP_LT" => some .less
  | "VV_LOOP_LE" => some .atMost
  | "VV_LOOP_GT" => some .greater
  | "VV_LOOP_GE" => some .atLeast
  | "VV_LOOP_EQ" => some .equal
  | "VV_LOOP_NE" => some .different
  | _ => none

private def literal (ts : Tokens) : Option (UInt64 × Tokens) := do
  let (.literal .u64 n,tail) ← Parser.expression {} ts | none
  guard (0 ≤ n && n < 2^64)
  return (n.toNat.toUInt64,tail)

def Count.parse (scope : Parser.Scope) (local_ : String) : Tokens → Option Count
  | .symbol "(" :: .name dst :: .symbol "=" :: ts => do
    guard (dst == local_)
    let (expr,[.symbol ",",.name "true",.symbol ")"]) ← Parser.expression scope ts | none
    let .cond (.binary .gt hi lo) _ _ := expr | none
    guard (decide (expr = distance hi lo))
    return .inline hi lo
  | .name "vv_rt_loop_count" :: .symbol "(" :: ts => do
    let (start,.symbol "," :: ts) ← Parser.expression scope ts | none
    let (limit,.symbol "," :: .name down :: .symbol "," :: ts) ← Parser.expression scope ts | none
    let (step,.symbol "," :: .name negative :: .symbol "," :: ts) ← literal ts | none
    let (phase,[.symbol ",",.name test,.symbol ",",.name post,.symbol ",",.symbol "&",.name out,.symbol ")"]) ← literal ts | none
    guard (out == local_)
    return .runtime start limit ⟨← boolean down,step,← boolean negative,phase,← relation test,← boolean post⟩
  | _ => none

private def clauses (depth : Nat) (acc : Tokens) (parts : List Tokens) : Tokens → Option (List Tokens × Tokens)
  | [] => none
  | .symbol "(" :: rest => clauses (depth+1) (.symbol "(" :: acc) parts rest
  | .symbol ")" :: rest =>
    if depth = 0 then some ((acc.reverse :: parts).reverse,rest)
    else clauses (depth-1) (.symbol ")" :: acc) parts rest
  | .symbol "&&" :: rest =>
    if depth = 0 then clauses 0 [] (acc.reverse :: parts) rest
    else clauses depth (.symbol "&&" :: acc) parts rest
  | token :: rest =>
    if depth = 0 && token ∈ [.symbol "||",.symbol "?",.symbol ":",.symbol ","] then none
    else clauses depth (token :: acc) parts rest

private def condition (scope : Parser.Scope) (ts : Tokens) : Option Expr := do
  let (test,[]) ← Parser.expression scope ts | none
  return test

private def gather (scope : Parser.Scope) (local_ : String) (before : List Expr) : List Tokens → Option Guard
  | [] => none
  | test :: more => do
    if let some count := Count.parse scope local_ test then return ⟨before.reverse,count,← more.mapM (condition scope)⟩
    gather scope local_ ((← condition scope test) :: before) more

def Guard.parts (ts : Tokens) := clauses 0 [] [] ts

def Guard.parse (ts : Tokens) (scope : Parser.Scope := {}) (local_ := "laps") : Option (Guard × Tokens) := do
  let (parts,rest) ← Guard.parts ts
  return (← gather scope local_ [] parts,rest)

end Vive.C.Scalar.Ordered
