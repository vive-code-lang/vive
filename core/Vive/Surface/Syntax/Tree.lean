-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Token

/-! Located expressions shared by lowering and the independent reader. -/
namespace Vive.Surface

inductive Expr where
  | literal (token : Token) (value : Nat)
  | boolean (site : Site) (value : Bool)
  | name (token : Token)
  | unary (op : Token) (arg : Expr)
  | binary (op : Token) (lhs rhs : Expr)
  | call (name : Token) (args : Array Expr)
  | field (root : Expr) (name : Token)
  | index (root : Expr) (site : Site) (position : Expr)
  | window (root : Expr) (site : Site) (first stop : Expr)
  | awaitTask (token : Token) (arg : Expr)
  deriving Inhabited, Repr

namespace Expr

/-- Right operands awaiting the value of their left prefix. -/
inductive Infix (bound : Nat) where
  | done
  | next (op : Token) (x y : Expr) (small : sizeOf y < bound) (rest : Infix bound)

/-- Read eligible infix operators in source order. Every operand
    passed to the reader is smaller than the original expression. -/
@[inline] def foldInfix [Monad m] (readOp : String → Bool) (op : Token) (x y : Expr)
    (hint : (arg : Expr) → sizeOf arg < sizeOf (Expr.binary op x y) → m α)
    (combine : Token → Expr → Expr → α → m α → m α) : m α := do
  have hx : sizeOf x < sizeOf (Expr.binary op x y) := by simp_wf; omega
  let left ← if readOp op.text then walk x hx .done else hint x hx
  combine op x y left (hint y (by simp_wf; omega))
where
  @[specialize] finish (value : α) : Infix (sizeOf (Expr.binary op x y)) → m α
    | .done => pure value
    | .next t a b small rest => do finish (← combine t a b value (hint b small)) rest

  @[specialize] walk (arg : Expr) (smaller : sizeOf arg < sizeOf (Expr.binary op x y))
      (rest : Infix (sizeOf (Expr.binary op x y))) : m α :=
    let start := fun () => do finish (← hint arg smaller) rest
    match arg with
    | .binary t a b =>
      if readOp t.text then
        let rest := Infix.next t a b (Nat.lt_trans (by simp_wf; omega) smaller) rest
        walk a (Nat.lt_trans (by simp_wf; omega) smaller) rest
      else start ()
    | _ => start ()

end Expr

def inclusiveRange? : String → Option Bool
  | "in .." => some false
  | "in ..=" => some true
  | _ => none

def membership (op : String) := op == "in []" || op == "in bytes" || (inclusiveRange? op).isSome

/-- A synthesized integer has a location but no authored spelling. -/
def Expr.literalAt (site : Site) (n : Nat) : Expr := .literal (site.token "") n

def Expr.isChoice (e : Expr) := e matches .call {text := "if word", ..} _

def Expr.site : Expr → Site
  | .literal t _ => t.toSite
  | .boolean s _ | .index _ s _ | .window _ s .. => s
  | .name t | .unary t _ | .binary t .. | .call t _ | .field _ t |
    .awaitTask t _ => t.toSite

/-- Recover a bare spelling when a place alias is also a code name. An
    explicitly dotted field has no such spelling. -/
def Expr.bareName? : Expr → Option Token
  | .name n => some (n.toSite.token n.tagName)
  | .field _ f => f.constructorName.map f.toSite.token
  | .index _ site (.name idx) | .index _ site (.literal idx _) |
    .index _ site (.unary idx@{text := "@", ..} _) =>
    if idx.line == site.line && idx.column == site.column then idx.constructorName.map site.token else none
  | _ => none

/-- Collect in source order. A written path stops at the nearest alias. -/
@[specialize] def Expr.members (src : Expr) (key : Token → α) (written := false)
    (rest : List α := []) : Expr × List α :=
  match src with
  | .field base t => if written && t.constructorName.isSome then (src,rest)
    else base.members key written (key t::rest)
  | _ => (src,rest)

/-- A field of an indexed item still uses that item's coordinates. -/
def Expr.isIndexed : Expr → Bool
  | .field src _ => src.isIndexed
  | e => e matches .index ..

@[inline] def Expr.placePath? (src : Expr) (key : Token → α) : Option (Token × List α) :=
  match src.members key with
  | (.name n,fields) => if n.isColumn then none else some (n,fields)
  | _ => none

@[inline] def Expr.namedSelector? (src : Expr) (key : Token → α) : Option (Token × List α) :=
  let (root,path) := src.members key true
  root.bareName?.map (·,path)

/-- Keep the stop coordinate separate so an editing bound cannot
    cause the start expression to run a second time. -/
def Expr.windowEnd (dots : Token) (stop : Expr) : Expr :=
  .unary {dots with text := if dots.text == "..=" then "window last" else "window end"} stop

def Expr.windowEnd? : Expr → Option Expr
  | .unary {text := "window end", ..} stop | .unary {text := "window last", ..} stop => some stop
  | _ => none

def Expr.inclusiveEnd (e : Expr) := e matches .unary {text := "window last", ..} _

def Expr.windowExtent (dots : Token) (first stop : Expr) : Expr := Id.run do
  if let .literal _ i := first then
    if i == 0 && dots.text == ".." then return stop
    if let .literal _ j := stop then
      let limit := j + (dots.text == "..=").toNat
      if i ≤ j && limit < UInt64.size then return .literalAt stop.site (limit - i)
  return .windowEnd dots stop

/-- A byte address applies to the entire subscript, including its effects. -/
def Expr.bytePosition? : Expr → Option Expr
  | .unary {text := "@", ..} pos => some pos
  | _ => none

def Expr.atByte (pos : Expr) := Expr.unary (pos.site.token "@") pos

/-- An indexed method keeps the written suffix as its callee token.
    The indexed place is the first argument, including its original
    subscript expressions. The bare dot is a contextual constructor. -/
def Token.indexedMethod? (t : Token) : Option String :=
  if t.text.startsWith "." && t.text != "." then some (t.text.drop 1) else none

private def Expr.afterIndex : Expr → Bool
  | .index .. | .window .. => true
  | .field owner _ => owner.afterIndex
  | _ => false

def Expr.methodCandidate (base : Expr) (next : Token) : Bool :=
  (next.text == "(" || next.text == "<") && base.afterIndex

def Expr.indexedMethodCall : Expr → Bool
  | .call t _ => t.indexedMethod?.isSome
  | _ => false

def Token.methodSuffix (method : Token) : Token := {method with text := "." ++ method.text}

end Vive.Surface
