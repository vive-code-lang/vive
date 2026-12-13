-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Token

/-! Located expressions and statements used by elaboration and lowering. -/
namespace Vive.Surface

inductive TypeRef where
  | named (token : Token)
  | host (token : Token)
  | result (ok err : Token)
  deriving Inhabited, Repr

def TypeRef.spelling : TypeRef → String
  | .named n => n.text | .host n => "host " ++ n.text
  | .result ok err => "Result[" ++ ok.text ++ "," ++ err.text ++ "]"

/-- Rename lexical type references. A host record belongs to its foreign catalog. -/
@[inline] def TypeRef.mapNamesM [Monad m] (f : Token → m Token) : TypeRef → m TypeRef
  | .named n => do return .named (← f n)
  | .host n => pure (.host n)
  | .result ok err => do return .result (← f ok) (← f err)

/-- Recover both payload names from a local binding's compact Result annotation. -/
def TypeRef.resultNames? (name : String) : Option (String × String) := do
  let rest ← name.toSubstring.dropPrefix? "Result[".toSubstring
  let body ← rest.dropSuffix? "]".toSubstring
  let [ok,err] := body.splitOn "," | none
  return (ok.toString,err.toString)

mutual
  inductive Expr where
    | literal (token : Token) (value : Nat)
    | boolean (site : Site) (value : Bool)
    | name (token : Token)
    | unary (op : Token) (arg : Expr)
    | binary (op : Token) (lhs rhs : Expr)
    | call (name : Token) (args : Array Expr)
    | matchValue (keyword : Token) (scrutinee : Expr) (arms : Array (Token × Array Token × Token × Expr))
    | field (root : Expr) (name : Token)
    | index (root : Expr) (site : Site) (position : Expr)
    | window (root : Expr) (site : Site) (first stop : Expr)
    | propagate (token : Token) (arg : Expr)
    | spawn (group : Token) (body : Array Stmt)
    | awaitTask (token : Token) (arg : Expr)
    deriving Inhabited, Repr

  inductive Stmt where
    | bind (name : Token) (annotation : Option Token) (value : Expr)
    | assign (name : Token) (value : Expr)
    | store (name : Token) (index value : Expr)
    | ret (s : Site) (value : Option Expr)
    | branch (condition : Expr) (yes no : Array Stmt)
    | loop (condition : Expr) (body : Array Stmt)
    | count (name : Token) (bound : Expr) (body : Array Stmt)
    | transfer (token : Token)
    | matchValue (token : Token) (value : Expr) (arms : Array (Token × Array Token × Array Stmt))
    | patternBind (tag : Token) (names : Array Token) (value : Expr) (failure : Array Stmt)
    | unpack (token : Token) (names : Array Token) (value : Expr)
    | assignField (name field : Token) (value : Expr)
    | capture (name : Token) (value : Expr)
    | taskScope (group : Token) (body : Array Stmt)
    | usingOwner (policy name : Token) (value : Expr)
    deriving Inhabited, Repr
end

def inclusiveRange? : String → Option Bool
  | "in .." => some false
  | "in ..=" => some true
  | _ => none

def membership (op : String) := op == "in []" || op == "in bytes" || (inclusiveRange? op).isSome

/-- A synthesized integer has a location but no authored spelling. -/
def Expr.literalAt (site : Site) (n : Nat) : Expr := .literal (site.token "") n

def Expr.site : Expr → Site
  | .literal t _ => t.toSite
  | .boolean s _ | .index _ s _ | .window _ s .. => s
  | .name t | .unary t _ | .binary t .. | .call t _ | .field _ t |
    .propagate t _ | .spawn t _ | .awaitTask t _ | .matchValue t .. => t.toSite

def Stmt.site : Stmt → Site
  | .ret s _ => s
  | .branch e .. | .loop e _ => e.site
  | .bind t .. | .assign t _ | .store t .. | .count t .. | .transfer t | .matchValue t .. |
    .patternBind t .. | .unpack t .. | .assignField t .. | .capture t _ | .taskScope t _ |
    .usingOwner t .. => t.toSite

abbrev StatementHeads := Std.HashMap (Nat × Nat) Token

/-- Recover a bare spelling when a place alias is also a code name. An
    explicitly dotted field has no such spelling. -/
def Expr.bareName? : Expr → Option Token
  | .name n => some (n.toSite.token n.tagName)
  | .field _ f => f.constructorName.map f.toSite.token
  | .index _ site (.name idx) | .index _ site (.literal idx _) |
    .index _ site (.unary idx@{text := "@", ..} _) =>
    if idx.line == site.line && idx.column == site.column then idx.constructorName.map site.token else none
  | _ => none

/-- Recover a named place after expansion of its saved indices. A
    written member after the alias remains a separate field selector. -/
def Expr.namedSelector? (src : Expr) : Option (Token × List String) :=
  if let some spelling := src.bareName? then some (spelling,[]) else
    match src with
    | .field base member => do
      let (root,path) ← base.namedSelector?
      return (root,path ++ [member.text])
    | _ => none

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

def Expr.methodCandidate (base : Expr) (logical : Bool) (next : Token) : Bool :=
  logical && (next.text == "(" || next.text == "<") && base.afterIndex

def Expr.indexedMethodCall : Expr → Bool
  | .call t _ | .propagate _ (.call t _) => t.indexedMethod?.isSome
  | _ => false

def Token.methodSuffix (method : Token) : Token := {method with text := "." ++ method.text}

end Vive.Surface
