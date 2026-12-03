-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Scope

/-! The lexical binding relation of source expressions, including the scope of each outcome arm. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

def push (bs : Scope) (t : Token) := if t.text = "_" then bs else t :: bs

def extended (bs : Scope) (names : Array Token) := names.toList.foldl push bs

def declaredNames (r : Origin) (names : Array Token) := ∀ t ∈ names, t.text ≠ "_" → introduces r t

/-- Immediate operands checked with exactly the enclosing scope.
    Pattern arms have their own extended scopes. -/
def operands : Expr → List Expr
  | .name .. | .literal .. | .boolean .. | .spawn .. => []
  | .unary _ arg | .propagate _ arg | .awaitTask _ arg => [arg]
  | .binary _ a b => [a,b]
  | .call _ args => args.toList
  | .matchValue _ value _ => [value]
  | .field root _ => [root]
  | .index root _ pos => [root,pos]
  | .window root _ lo hi => [root,lo,hi]

/-- A binding edge in the authored expression. A reference selects
    the nearest same-named declaration at this exact syntax node. -/
inductive Expression : Scope → Expr → Key → Token → Prop
  | name (visible : nearest bs t.text = some tok) : Expression bs (.name t) t.toSite.key tok
  | operand (mem : child ∈ operands e) (link : Expression bs child k tok) : Expression bs e k tok
  | declaration (in_ : (tag,names,marker,body) ∈ arms) (bound : t ∈ names) (kept : t.text ≠ "_") :
      Expression bs (.matchValue key e arms) t.toSite.key t
  | arm (in_ : (tag,names,marker,body) ∈ arms) (link : Expression (extended bs names) body k tok) :
      Expression bs (.matchValue key e arms) k tok

def All (r : Origin) (bs : Scope) (e : Expr) := ∀ k t, Expression bs e k t → r k t

theorem All.name (h : All r bs (.name t)) : refers r bs t := fun _ hit => h _ _ (.name hit)

theorem All.operand (h : All r bs e) (mem : x ∈ operands e) : All r bs x := fun _ _ ref => h _ _ (.operand mem ref)

theorem All.binders (h : All r bs (.matchValue key e arms)) (mem : (tag,names,marker,body) ∈ arms) : declaredNames r names :=
  fun _ hit bound => h _ _ (.declaration mem hit bound)

theorem All.arm (h : All r bs (.matchValue key e arms)) (mem : (tag,names,marker,body) ∈ arms) :
    All r (extended bs names) body := fun _ _ ref => h _ _ (.arm mem ref)

end ViveProofs.Inference.Origins
