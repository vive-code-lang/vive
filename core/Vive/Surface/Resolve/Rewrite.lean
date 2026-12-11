-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Qualified
import Vive.Surface.Syntax.Declarations
import Vive.Surface.Syntax.Scope

namespace Vive.Surface

/-- Rewrite only references to lexical declarations. Bindings, field selectors,
    match tags, and other locally bound names stay in their authored scopes. -/
structure NameRewrite where
  call : Token → Except String Token
  annotation : Token → Except String Token
  selector : Expr → Token → Except String TokenRole := fun _ t => pure t.role

/-- A qualified sum constructor shares the owner's type identity. Keep the
    full source spelling so an unrelated expected sum cannot capture its tag. -/
def NameRewrite.constructor? (find : Token → Option (String × Decl)) (t : Token) : Option Token := do
  let (owner,_) ← Identifier.qualified t.text
  let (key,decl) ← find {t with text := owner}
  guard (decl.value matches .sum _)
  return {t with text := key, role := .sumTag t.text}

/-- Qualify a possible type without claiming the root of a value projection.
    Only the expression checker knows the local bindings at this use. -/
def endpointRole (resolve : Token → Except String Token) (owner : Expr) (field : Token) : Except String TokenRole := do
  let some (root,label) := endpointHead? owner field | return field.role
  let t := label.elim root fun name => {root with text := root.text ++ "." ++ name.text}
  let .ok ty := resolve t | return field.role
  return .endpoint ty.text

/-- Resolve local annotations at their authored site. A host type keeps
    its foreign spelling. Result payloads use the signature resolver. -/
def NameRewrite.localType (named : Token → Except String Token)
    (resolve : TypeRef → Except String TypeRef) (t : Token) : Except String Token := do
  if t.text.startsWith "host " then return t
  let some (ok,err) := TypeRef.resultNames? t.text | named t
  let ref ← resolve (.result {t with text := ok} {t with text := err})
  return {t with text := ref.spelling}

mutual
  def NameRewrite.expr (r : NameRewrite) : Expr → Except String Expr
    | .call t args => do return .call (← r.call t) (← args.mapM r.expr)
    | .unary t x => do return .unary t (← r.expr x)
    | .binary t x y => do return .binary t (← r.expr x) (← r.expr y)
    | .field e n => do return .field (← r.expr e) {n with role := ← r.selector e n}
    | .index x at_ i => do return .index (← r.expr x) at_ (← r.expr i)
    | .window x at_ a b => do return .window (← r.expr x) at_ (← r.expr a) (← r.expr b)
    | .propagate t x => do return .propagate t (← r.expr x)
    | .matchValue t value arms => do
      let arms ← arms.mapM r.valueArm
      return .matchValue t (← r.expr value) arms
    | .spawn t b => do return .spawn t (← b.mapM r.stmt)
    | .awaitTask t x => do return .awaitTask t (← r.expr x)
    | x@(.literal ..) | x@(.boolean ..) | x@(.name ..) => pure x
  termination_by e => sizeOf e

  def NameRewrite.valueArm (r : NameRewrite) :
      Token × Array Token × Token × Expr → Except String (Token × Array Token × Token × Expr)
    | (tag, names, arrow, e) => do return (tag, names, arrow, ← r.expr e)
  termination_by arm => sizeOf arm

  def NameRewrite.stmt (r : NameRewrite) : Stmt → Except String Stmt
    | .bind n ty e => do return .bind n (← ty.mapM r.annotation) (← r.expr e)
    | .assign n e => do return .assign n (← r.expr e)
    | .store n i e => do return .store n (← r.expr i) (← r.expr e)
    | .ret n (some e) => do return .ret n (some (← r.expr e))
    | .ret n none => pure (.ret n none)
    | .branch e yes no => do return .branch (← r.expr e) (← yes.mapM r.stmt) (← no.mapM r.stmt)
    | .loop e b => do return .loop (← r.expr e) (← b.mapM r.stmt)
    | .count n e b => do return .count n (← r.expr e) (← b.mapM r.stmt)
    | .matchValue n e arms => do
      let arms ← arms.mapM r.statementArm
      return .matchValue n (← r.expr e) arms
    | .patternBind t ps e b => do return .patternBind t ps (← r.expr e) (← b.mapM r.stmt)
    | .unpack n ps e => do return .unpack n ps (← r.expr e)
    | .assignField n f e => do return .assignField n f (← r.expr e)
    | .capture n e => do return .capture n (← r.expr e)
    | .taskScope n b => do return .taskScope n (← b.mapM r.stmt)
    | .usingOwner p n e => do return .usingOwner p n (← r.expr e)
    | tr@(.transfer _) => pure tr
  termination_by st => sizeOf st

  def NameRewrite.statementArm (r : NameRewrite) :
      Token × Array Token × Array Stmt → Except String (Token × Array Token × Array Stmt)
    | (tag, names, body) => do return (tag, names, ← body.mapM r.stmt)
  termination_by arm => sizeOf arm
end

end Vive.Surface
