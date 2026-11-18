-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax

namespace Vive.Surface.Concurrency

/-- One fallible launch, one foreground computation, then an immediate join.
    The two calls retain their original tokens for typing and source maps. -/
structure Scope where
  observation : Token
  foregroundName : Token
  childName : Token
  foregroundAnnotation : Option Token
  childAnnotation : Option Token
  foreground : Expr
  child : Expr
  tail : Array Stmt
  deriving Inhabited, Repr

/-- A syntactic candidate only. Admission must establish the checked binding
    identities and the unchanged canonical extent before lowering this shape. -/
structure Partition where
  leftRoot : Token
  rightRoot : Token
  leftPivot : Token
  rightPivot : Token
  extent : Token
  deriving Inhabited

def partition? (s : Scope) : Option Partition := do
  let .call _ left := s.foreground | none
  let .call _ right := s.child | none
  let #[.window (.name l) _ (.literal _ 0) (.name p)] := left.filter fun e => e matches .window .. | none
  let #[.window (.name r) _ (.name q) (.name n)] := right.filter fun e => e matches .window .. | none
  return {leftRoot := l, rightRoot := r, leftPivot := p, rightPivot := q, extent := n}

mutual
  private partial def occurrence (name : String) : Expr → Option Site
    | .name t => if t.text == name then some t.toSite else none
    | .spawn t _ | .awaitTask t _ => some t.toSite
    | .unary _ a | .propagate _ a | .field a _ => occurrence name a
    | .binary _ a b | .index a _ b => occurrence name a <|> occurrence name b
    | .window a _ b c => occurrence name a <|> occurrence name b <|> occurrence name c
    | .matchValue _ value arms => occurrence name value <|> arms.findSome? (fun (_,_,_,e) => occurrence name e)
    | .call _ args => args.findSome? (occurrence name)
    | _ => none

  private partial def statementOccurrence (name : String) : Stmt → Option Site
    | .taskScope t _ => some t.toSite
    | .bind _ _ e | .assign _ e | .assignField _ _ e | .capture _ e
      | .unpack _ _ e | .usingOwner _ _ e => occurrence name e
    | .store _ index e => occurrence name index <|> occurrence name e
    | .ret _ e => e.bind (occurrence name)
    | .branch c a b => occurrence name c <|> a.findSome? (statementOccurrence name) <|>
        b.findSome? (statementOccurrence name)
    | .loop c b | .count _ c b | .patternBind _ _ c b =>
        occurrence name c <|> b.findSome? (statementOccurrence name)
    | .matchValue _ e arms => occurrence name e <|>
        arms.findSome? fun a => a.2.2.findSome? (statementOccurrence name)
    | .transfer _ => none
end

private def checkCall (path : String) (observation : Token) (value : Expr) (partitioned := false) : Except String Unit := do
  let .call _ args := value | failAt path value.site "S_UNSUPPORTED" "a task worker must be a direct Source call"
  for arg in args do
    match arg with
    | .name t => if t.text == observation.text then
        failAt path t.toSite "S_SCOPE" "an observation cannot be captured by a worker"
    | .literal .. | .boolean .. => pure ()
    | .window .. =>
      unless partitioned do
        failAt path arg.site "S_UNSUPPORTED" "task captures must be names or literals"
      if let some site := occurrence observation.text arg then
        failAt path site "S_SCOPE" "an observation cannot be captured by a worker"
    | _ => failAt path arg.site "S_UNSUPPORTED" "task captures must be names or literals"

def scope (path : String) (group : Token) (body : Array Stmt) : Except String Scope := do
  let bad := fun (site : Site) (message : String) => failAt (α := Scope) path site "S_SCOPE" message
  let some (Stmt.bind obs none (Expr.propagate _ (Expr.spawn target children))) := body[0]? |
    return ← bad group.toSite "scope must begin by binding (spawn group { return worker(...); })?"
  let #[Stmt.ret _ (some child)] := children |
    return ← bad target.toSite "a spawned body must return one worker call"
  if target.text != group.text then return ← bad target.toSite "spawn must name its enclosing scope"
  let some (Stmt.bind fg fgAnn foreground) := body[1]? |
    return ← bad group.toSite "spawn must be followed by a foreground worker binding"
  let some (Stmt.bind bg bgAnn (Expr.awaitTask _ (Expr.name observed))) := body[2]? |
    return ← bad group.toSite "the foreground call must be followed by await of the child"
  if observed.text != obs.text then return ← bad observed.toSite "await must name this scope's observation"
  if obs.text == fg.text || obs.text == bg.text || fg.text == bg.text then
    failAt path bg.toSite "S_DUPLICATE" "the observation and worker result bindings must be distinct"
  let tail := body.extract 3 body.size
  let parsed : Scope := {observation := obs, foregroundName := fg, childName := bg,
    foregroundAnnotation := fgAnn, childAnnotation := bgAnn, foreground, child, tail}
  let partitioned := (partition? parsed).isSome
  checkCall path obs child partitioned
  checkCall path obs foreground partitioned
  if tail.isEmpty then return ← bad group.toSite "scope must return after awaiting the child"
  if let some site := tail.findSome? (statementOccurrence obs.text) then
    return ← bad site "an observation cannot escape, be awaited twice, or start a nested task"
  return parsed

end Vive.Surface.Concurrency
