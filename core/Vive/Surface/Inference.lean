-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax

namespace Vive.Surface

/-- Literal operations have no default numeric domain. Connect their equality constraints
    to a named input, annotation, argument or result before selecting a carrier. -/
private structure Domains where
  parents : Array Nat := #[0]
  ranks : Array Nat := #[0]
  sites : Array Site := #[⟨0,0⟩]
  names : Std.HashMap String Nat := {}
  deriving Inhabited

private abbrev Infer := StateM Domains

private def freshVar (s : Site) : Infer Nat := do
  let d ← get
  let i := d.parents.size
  set {d with parents := d.parents.push i, ranks := d.ranks.push 0, sites := d.sites.push s}
  return i

private partial def root (i : Nat) : Infer Nat := do
  let p := (← get).parents[i]!
  if p == i then return i
  let r ← root p
  if r != p then modify fun d => {d with parents := d.parents.set! i r}
  return r

private def equate (x y : Nat) : Infer Nat := do
  let a ← root x; let b ← root y
  if a == b then return a
  let d ← get
  -- Zero identifies the declared domain. Remaining sets use union by rank.
  let (p,q) := if b == 0 || (a != 0 && d.ranks[a]! < d.ranks[b]!) then (b,a) else (a,b)
  let ranks := if d.ranks[p]! == d.ranks[q]! then d.ranks.set! p (d.ranks[p]!+1) else d.ranks
  set {d with ranks, parents := d.parents.set! q p}
  return p

private partial def inferExpr : Expr → Infer Nat
  | .literal s _ => freshVar s
  | .name t => do return (← get).names.getD t.text 0
  | .boolean .. => pure 0
  | .unary t arg => do
    let x ← inferExpr arg
    if t.text == "!" then discard <| equate x 0
    return x
  | .binary op lhs rhs => do
    let l ← inferExpr lhs
    if op.text == "<<" || op.text == ">>" then
      if !(rhs matches .literal ..) then discard <| inferExpr rhs
      return l
    let joined ← equate l (← inferExpr rhs)
    if op.text == "&&" || op.text == "||" then discard <| equate joined 0
    if ["==","!=","<","<=",">",">=","&&","||"].contains op.text then return 0
    return joined
  | .call _ args => do
    for a in args do discard <| equate 0 (← inferExpr a)
    return 0
  | .field e _ => do discard <| inferExpr e; return 0
  | .window e _ first stop => do
    discard <| inferExpr e
    for bound in [first,stop] do
      if !(bound matches .literal ..) then discard <| inferExpr bound
    return 0
  | .index e _ i => do
    discard <| inferExpr e
    if !(i matches .literal ..) then discard <| inferExpr i
    return 0

private def lexical (action : Infer Unit) : Infer Unit := do
  let before := (← get).names
  action
  modify fun d => {d with names := before}

private partial def inferBlock (stmts : Array Stmt) : Infer Unit := do
  for stmt in stmts do
    match stmt with
    | .bind name ann value =>
      let var ← inferExpr value
      if ann.isSome then discard <| equate var 0
      modify fun d => {d with names := d.names.insert name.text var}
    | .assign name value => discard <| equate ((← get).names.getD name.text 0) (← inferExpr value)
    | .store _ i v =>
      for x in [i,v] do if !(x matches .literal ..) then discard <| inferExpr x
    | .ret _ (some v) => discard <| equate 0 (← inferExpr v)
    | .branch c yes no =>
      discard <| equate 0 (← inferExpr c)
      lexical (inferBlock yes); lexical (inferBlock no)
    | .loop c body => discard <| equate 0 (← inferExpr c); lexical (inferBlock body)
    | .count name n body =>
      let v ← inferExpr n
      lexical do
        modify fun d => {d with names := d.names.insert name.text v}
        inferBlock body
    | _ => pure ()

def checkDomains (file : String) (stmts : Array Stmt) : Except String Unit := do
  let solve : Infer (Option Site) := do
    inferBlock stmts
    for i in [1:(← get).parents.size] do
      if (← root i) != 0 then return some (← get).sites[i]!
    return none
  if let some s := solve.run' {} then failAt file s "S_INFERENCE" "unresolved numeric contract; add an annotation"

end Vive.Surface
