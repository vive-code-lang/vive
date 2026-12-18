-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Qualified
import Vive.Core.ByteLiterals.Decode
import Vive.Surface.Intrinsic.Values
import Vive.Surface.Syntax.Cursor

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
  let size ← Core.ByteLiterals.measure t.text
  return some (if property == "len" then size else 1)

def fieldPath (e : Expr) := e.members Token.text

/-- Storage operands retain the private binding of a fragment local. -/
def storagePlace? (src : Expr) : Option Token := do
  if let .name root := src then return root
  let (.name root,fields) := fieldPath src | none
  return {root with text := ".".intercalate (root.text :: fields)}

def catalogName? (src : Expr) : Option Token := do
  let (root,fields) ← src.namedSelector? Token.text
  let root := root.unquoted
  guard (Identifier.valid root.text true)
  return {root with text := ".".intercalate (root.text :: fields)}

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

def sameSelector (place : String → String) : Expr → Expr → Bool
  | .name x, .name y => x.text == y.text || place x.text == place y.text
  | .literal _ x, .literal _ y => x == y
  | .field a x, .field b y => x.text == y.text && sameSelector place a b
  | .index a _ x, .index b _ y =>
    (x matches .name .. | .literal ..) && sameSelector place x y && sameSelector place a b
  | _, _ => false

/-- Two cuts may share the projection when the entire field path agrees. -/
def sameWindowParent (place : String → String) : Expr → Expr → Bool
  | .window a .., .window b .. => sameSelector place a b
  | _, _ => false

/-- Only windows at the same named or literal subscripts can share
    the resident selected by an edited window. -/
def siblingWindows (place : String → String) : Expr → Expr → Bool
  | .window root .., .window other .. => sameSelector place (fieldPath root).1 (fieldPath other).1
  | _, _ => false

private def firstResident : Expr → Option Expr
  | e@(.index base ..) => (firstResident base).orElse fun _ => some e
  | .field base .. | .window base .. => firstResident base
  | _ => none

/-- Select a shared field through the same editor that lends a sibling field.
    Lowering the shared argument first would borrow the whole parent store. -/
def sharesResident (place : String → String) (arg other : Expr) (byRef : Bool) : Bool :=
  if !byRef then siblingWindows place arg other else
    match firstResident arg, firstResident other with
    | some a, some b => sameSelector place a b
    | _, _ => false

def editsResident (place : String → String) (arg : Expr) (byRef : Bool) : Expr → Bool
  | .unary op e => op.text == "edit" && sharesResident place arg e (byRef || !(e matches .window ..))
  | _ => false

/-- Plain edits exchange a resident. A cut or byte projection can
    borrow a field in place unless a sibling exchanges that row. -/
@[specialize] def residentEdits {m} [Monad m] (peers : Array Expr)
    (projection : Expr → m (Option α)) : m (Array Expr) := do
  let mut rows := #[]
  for peer in peers do
    let .unary {text := "edit", ..} e := peer | continue
    if e matches .window .. then continue
    let some row := firstResident e | continue
    if (← projection e).isNone then rows := rows.push row
  return rows

def memberPath? (symbols : Option ValueNames) (path : String) (site : Site := default) : Option Expr := do
  guard (symbols.any (·.selected?.isSome) && path.contains '.')
  let root :: keys := path.splitOn "." | none
  return keys.foldl (fun base key => selectedField symbols base (site.token key)) (.name (site.token root))

/-- Keep ordinary named child paths as places. When a member requires a
    checked index, its operand reader stages the complete expression. -/
def selectedPath (symbols : Option ValueNames) (path : String) : String :=
  match (memberPath? symbols path).map fieldPath with
  | some (.name root,fields) => ".".intercalate (root.text :: fields)
  | _ => path

def tupleRole (name : Token) : String :=
  if let some (_,key) := Identifier.qualified name.text then key else name.operandName.unquoted.text

structure ResultSpread where
  position : Nat
  fill : Bool
  supply : String → Expr

/-- At the declared width, each typed zero already occupies one place. -/
def resultRange? (es : Array Expr) (width : Nat) : Option ResultSpread := Id.run do
  if es.size == width && es.all (fun e => !rangeArgument e || (e matches .unary _ (.literal _ 0))) then return none
  for e in es, i in [:es.size] do
    match operandRange? e with
    | some (.fill value) => return some ⟨i,true,fun _ => value⟩
    | some (.fields source) => return some ⟨i,false,fun key => .field source (e.site.token key)⟩
    | _ => continue
  return none

inductive CallOperand where
  | place (name : String)
  | window (root : String) (offset count : Expr)
  | resident (arg : Expr)
  deriving Inhabited

/-- Keep subscripts from the expression parser, including those
    supplied by a place alias at the base of a window. -/
def compoundOperand (e : Expr) :=
  match (fieldPath (residentRoot e)).1 with
  | .name .. | .literal .. => false
  | _ => true

structure FrameActual where
  mode? : Option Token
  value : CallOperand
  label? : Option Token := none
  origin? : Option Token := none
  writeback? : Option Token := none
  deriving Inhabited

def FrameActual.atName (t : Token) : FrameActual := {mode?:=none,value:=.place t.text,origin?:=some t}

def FrameActual.place (name : String) : FrameActual := {mode?:=none,value:=.place name}

end Vive.Surface.Frame
