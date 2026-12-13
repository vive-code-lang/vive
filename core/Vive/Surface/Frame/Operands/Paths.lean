-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Decode
import Vive.Surface.Syntax.Scope

/-! Interpret projected places, named operands and ranges in an expression. -/
namespace Vive.Surface.Frame

/-- Bare and projected ranges select places. A literal supplies a
    value at each position, preserving the typed zero initializer. -/
inductive OperandRange where
  | scope | fields (source : Expr) | fill (value : Expr)

def operandRange? (arg : Expr) : Option OperandRange := match arg with
  | .name t => if t.text == ".." then some .scope else none
  | .field e t => if t.text == ".." then some (.fields e) else none
  | e@(.unary t value) =>
    if t.text == ".." && !(t.role matches .initializer) then
      some (.fill (if value matches .literal _ 0 then e else value))
    else none
  | _ => none

def namedArgument? : Expr → Option (Token × Expr)
  | .binary colon (.name key) value => if colon.text == ":" then some (key, value) else none
  | _ => none

def rangeArgument (e : Expr) := (operandRange? e).isSome || (namedArgument? e).isSome

/-- A quoted operand has a constant extent, including when an open window
    supplies an implicit length read. Its dots belong to the payload. -/
def byteLiteralProperty? (base : Expr) (property : String) : Core.Result (Option Nat) := do
  let .name t := base | return none
  unless Core.ByteLiterals.quoted t.text && (property == "len" || property == "stride") do return none
  let bytes ← Core.ByteLiterals.decode t.text
  return some (if property == "len" then bytes.size else 1)

def fieldPath (e : Expr) : Expr × List String := collect e []
where
  collect : Expr → List String → Expr × List String
    | .field base field, fields => collect base (field.text :: fields)
    | base, fields => (base,fields)

def catalogName? (src : Expr) : Option Token := do
  let (root,fields) ← src.namedSelector?
  guard (Identifier.valid root.text)
  return {root with text := ".".intercalate (root.text :: fields)}

def extremum (name : String) := name == "min" || name == "max"

/-- Only a resolved built-in extremum folds from the left. Every pair
    keeps its own promotion, evaluation order and source location. -/
def extremumCall (t : Token) (args : Array Expr) : Expr :=
  if args.size < 2 then .call t args
  else args.foldl (fun x y => .binary t x y) args[0]! 1

def catalogRoot (t : Token) := t.text.takeWhile (· != '.')

/-- A cut, possibly followed by selections, computes a new receiver. -/
def clipped : Expr → Bool
  | .window .. => true
  | .field base _ => clipped base
  | _ => false

def Callables.projectsWindow (e : Expr) :=
  e matches .index (.window ..) .. | .field (.window ..) {text := "len", ..}

namespace Expressions

private def isProducer : Expr → Bool
  | .awaitTask .. | .call .. => true
  | .propagate _ arg => isProducer arg
  | _ => false

private def windowIndex (src : Expr × Expr) := src matches (.window .., .index ..)

/-- Select a field or index from a computed window or a producer's result. -/
def producer? (e : Expr) : Option (Expr × Expr) :=
  match e with
  | .unary {text := "&", ..} arg => producer? arg
  | .unary {text := "edit", ..} arg =>
    let source := producer? arg
    if clipped arg then source else source.filter windowIndex
  | .field base _ | .index base .. | .window base .. =>
    if isProducer base || Callables.projectsWindow e then some (base,e) else producer? base
  | _ => none

def indexedWindow? (e : Expr) :=
  (producer? e).filter windowIndex

/-- An indexed cut and its parent have the same element type. Use
    the stored parent only to select a method or byte layout. -/
def storedReceiver (e : Expr) : Expr :=
  if (indexedWindow? e).isSome then parent e false else e
where
  parent : Expr → Bool → Expr
    | .field src key, _ => .field (parent src false) key
    | .index src site i, _ => .index (parent src true) site i
    | .window src site i n, indexed => if indexed then parent src true else .window (parent src false) site i n
    | x, _ => x

end Expressions

def residentRoot : Expr → Expr
  | .window root .. => root
  | arg => arg

private def sameSelector : Expr → Expr → Bool
  | .name x, .name y => x.text == y.text
  | .literal _ x, .literal _ y => x == y
  | .field a x, .field b y => x.text == y.text && sameSelector a b
  | .index a _ x, .index b _ y =>
    (x matches .name .. | .literal ..) && sameSelector x y && sameSelector a b
  | _, _ => false

/-- Only windows at the same named or literal subscripts can share
    the resident selected by an edited window. -/
def siblingWindows : Expr → Expr → Bool
  | .window root .., .window other .. => sameSelector (fieldPath root).1 (fieldPath other).1
  | _, _ => false

private def firstResident : Expr → Option Expr
  | e@(.index base ..) => (firstResident base).orElse fun _ => some e
  | .field base .. | .window base .. => firstResident base
  | _ => none

/-- Select a shared field through the same editor that lends a sibling field.
    Lowering the shared argument first would borrow the whole parent store. -/
def sharesResident (arg other : Expr) (byRef : Bool) : Bool :=
  if !byRef then siblingWindows arg other else
    match firstResident arg, firstResident other with
    | some a, some b => sameSelector a b
    | _, _ => false

def editsResident (arg : Expr) (byRef : Bool) : Expr → Bool
  | .unary op e => op.text == "edit" && sharesResident arg e byRef
  | _ => false

def selectedParent (symbols : ValueNames) (base : Expr) (site : Site) (access : MemberAccess) : Expr :=
  match symbols.selected?.bind (· base access) with
  | some (.child child) => .field base (site.token child)
  | some .payload => .index base site (.literalAt site 0)
  | none => base

def selectedField (symbols : ValueNames) (base : Expr) (field : Token) : Expr :=
  .field (selectedParent symbols base field.toSite (.field field.text)) field

def memberPath? (symbols : Option ValueNames) (path : String) (site : Site := default) : Option Expr := do
  let symbols ← symbols
  guard (symbols.selected?.isSome && path.contains '.')
  let root :: keys := path.splitOn "." | none
  return keys.foldl (fun base key => selectedField symbols base (site.token key)) (.name (site.token root))

/-- Keep ordinary named child paths as places. When a member requires a
    checked index, its operand reader stages the complete expression. -/
def selectedPath (symbols : Option ValueNames) (path : String) : String :=
  match (memberPath? symbols path).map fieldPath with
  | some (.name root,fields) => ".".intercalate (root.text :: fields)
  | _ => path

def tupleRole (name : Token) : String :=
  if name.text.contains '.' then (name.text.splitOn ".").getLast! else name.text

/-- At the declared width, each typed zero already occupies one place. -/
def resultRange? (es : List Expr) (width : Nat) : Option (String → Expr) :=
  if es.length == width && es.all (fun e => !rangeArgument e || (e matches .unary _ (.literal _ 0))) then none
  else es.findSome? fun e => match operandRange? e with
    | some (.fill value) => some fun _ => value
    | some (.fields source) => some fun key => .field source (e.site.token key)
    | _ => none

inductive CallOperand where
  | place (name : String)
  | window (root : String) (offset count : Expr)
  | resident (arg : Expr)
  deriving Inhabited

def compoundOperand (e : Expr) :=
  match (fieldPath e).1 with
  | .index _ _ (.unary {text := "@", ..} _) => true
  | .name .. | .literal .. | .index .. | .window .. => false
  | _ => true

/-- Private copies stay with the caller on either exit. A computed
    transfer needs cleanup only until entry or if returned on refusal. -/
structure TemporaryOwner where
  formal : String
  site : Site
  place : String
  retained : Bool

def TemporaryOwner.returned (fields : Std.HashSet String) (o : TemporaryOwner) :=
  o.retained || fields.contains o.formal

structure FrameActual where
  mode? : Option Token
  value : CallOperand
  label? : Option Token := none
  origin? : Option Token := none
  deriving Inhabited

def FrameActual.atName (t : Token) : FrameActual := {mode?:=none,value:=.place t.text,origin?:=some t}

def FrameActual.place (name : String) : FrameActual := {mode?:=none,value:=.place name}

end Vive.Surface.Frame
