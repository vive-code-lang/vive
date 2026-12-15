-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Float
import Vive.Surface.Frame.CallScope.Storage
import Vive.Surface.Frame.Numeric
import Vive.Surface.Frame.Operands.Paths

namespace Vive.Surface.Frame

/-- Numeric conversions and IEEE intrinsics can only edit through their
    operands. A visible procedure of the same name keeps its own effects. -/
private def RecordShapes.numericBuiltin {m} [Monad m] (shapes : RecordShapes)
    (types : TypeNames) (bound : String → m Bool) (name : String) (arity : Nat) : m Bool := do
  let floating := if name == "static" then arity == 1
    else (Source.FloatIntrinsic.ofName? name).any (·.arity == arity)
  if floating && (shapes.lookup? name).isNone then return !(← bound name)
  unless arity == 1 do return false
  return (← shapes.numericConstructor? types bound name).isSome

@[specialize] private def writes {m} [Monad m] (builtin : Token → Nat → m Bool) : Expr → m Bool
  | .call t args => do
    unless t.role matches .integer _ do
      unless ← builtin t args.size do return true
    for arg in args do
      if ← writes builtin arg then return true
    return false
  | .unary op e => if op.text == "move" then pure true else writes builtin e
  | .propagate _ e | .field e _ => writes builtin e
  | .index a _ b => writes builtin a <||> writes builtin b
  | .binary op a b =>
    Expr.foldInfix (fun _ => true) op a b (fun arg _ => writes builtin arg)
      fun _ _ _ left right => if left then pure true else right
  | .window a _ b c => writes builtin a <||> writes builtin b <||> writes builtin c
  | _ => pure false

/-- Loan decisions keep every call, even a numeric conversion. -/
def mayEdit (e : Expr) := Id.run (writes (fun _ _ => pure false) e)

def RecordShapes.editsInput {m} [Monad m] (shapes : RecordShapes) (types : TypeNames) (e : Expr)
    (resolve : Token → m String) (declared : String → m Bool) : m Bool :=
  let bound := fun t name => do
    if (← resolve t) != name then return true
    declared name
  writes (fun t => shapes.numericBuiltin types (bound t) t.text) e

def Callables.abstractInput (s : Callables) (ty : String) : Bool :=
  !s.parameters.isEmpty && (s.parameters.contains ty ||
    (ty.endsWith ">" && s.storageType? ty matches some (.var _)))

/-- An abstract value may be an owner. Snapshot it only across an edit
    to its own place, so unrelated effects never require a copy. -/
abbrev InputEdits := Std.HashMap (Option String) Nat

namespace InputEdits

/-- A slot allocated by the operand already holds its value. Only
    earlier places may need a snapshot before a later edit. -/
@[inline] def capture {m} [Monad m] (slots : m (Array (String × String)))
    (value : m String) (later : Bool) : m (String × Bool) := do
  unless later do return (← value, false)
  let start := (← slots).size
  let src ← value
  return (src, ((← slots)[start:].findRev? (·.1 == src)).isNone)

/-- A hidden edit can select just one element or window. For aliasing
    with that selection, retain the name of its enclosing object. -/
private def owner? : Expr → Option Token
  | .name t => some t
  | .field x _ | .window x .. | .index x .. => owner? x
  | _ => none

private def place? (path : String → String) (e : Expr) : Option String :=
  if let .name t := e then some (path t.text) else
    match fieldPath e with
    | (.name t,fields) => some (path (".".intercalate (t.text :: fields)))
    | (base,_) => (owner? base).map fun t => path t.text

/-- In a result call an unmarked scalar names a value even when the
    worker edits its place through another input or a lexical capture. -/
def editSlots (path : String → String) (args : Array Expr)
    (hidden : List (String × CallMode)) : Std.HashSet String := Id.run do
  let mut slots : Std.HashSet String := {}
  for a in args do
    if let .unary {text := "edit", ..} place := a then
      if let some n := place? path place then slots := slots.insert n
  for (n,m) in hidden do
    if m == .edit then slots := slots.insert n
  return slots

@[inline] def savedRead (edits : Std.HashSet String) (path : String → String)
    (calls : Callables) (f : Source.Formal) : Expr → Bool
  | .name t => !edits.isEmpty && edits.contains (path t.text) && !f.type.any calls.reborrows
  | _ => false

/-- A read input keeps its descriptor on both exits. An exclusive
    window still grants write access to its backing storage. -/
structure Backing where
  calls : Callables
  placeType? : String → Option String
  held? : Option String := none

private def Backing.writable (b : Backing) (params : List String) (decl? : Option String) : Bool :=
  match decl?.bind b.calls.storageType? with
  | none | some (.var _) => true
  | some (.named n _) => params.contains n
  | some ty => ty.isExclusiveView

def targets (backing? : Option Backing) (path : String → String) (c : Callable) (args : List Expr)
    (captures : List (String × CallMode)) : List (Option String) := Id.run do
  -- A physical call lends storage. An ordinary argument or local capture
  -- can also pass the held place, even through an identity conversion.
  if let some held := backing?.bind (·.held?) then
    let exposed (n : String) := n == held || n.startsWith (held ++ ".")
    if !c.logical || captures.any (exposed ·.1) || args.any (fun arg =>
        (arg matches .call .. | .propagate ..) || (place? path arg).any exposed) then return [none]
  let mut out := []
  for (f,arg) in c.inputs.zip args do
    if (c.mode f matches .edit | .take | .frame) || backing?.any (·.writable c.typeParams f.type) then
      let place := match arg with
        | .unary t e => if t.text == "edit" || t.text == "move" then e else arg
        | _ => arg
      out := place? path place :: out
  for (n,mode) in captures do
    if (mode matches .edit | .take | .frame) || backing?.any (fun b => b.writable [] (b.placeType? n)) then
      out := some n :: out
  return out

/-- Once a declared target has been ruled out, a known constructor
    can only edit through its operands. -/
def unresolved (shapes : RecordShapes) (types : TypeNames) (t : Token) (args : Array Expr) : List (Option String) :=
  if (shapes.lookup? (types.resolve t.text)).isSome ||
      Id.run (shapes.numericBuiltin types (fun _ => pure false) t.text args.size) then [] else [none]

/-- The base of an index can select a byte order or call a procedure
    returning a collection. Visit the operands in both cases. -/
abbrev Application (m : Type → Type u) := (indexed : Bool) → Token → Array Expr → m (List (Option String))

private def visit {m} [Monad m] (path : String → String) (call : Application m)
    (index : Nat) (edits : InputEdits) (e : Expr) (indexed := false) : m InputEdits := do
  match e with
  | .call t args =>
    let mut out := (← call indexed t args).foldl (fun acc n => acc.insert n index) edits
    for arg in args.attach do out ← visit path call index out arg.val
    return out
  | .unary t a =>
    let out := if t.text == "move" then edits.insert (place? path a) index else edits
    visit path call index out a
  | .propagate _ a | .field a _ => visit path call index edits a
  | .index a _ b => visit path call index (← visit path call index edits a true) b
  | .binary _ a b => visit path call index (← visit path call index edits a) b
  | .window a _ b c => visit path call index (← visit path call index (← visit path call index edits a) b) c
  | _ => pure edits
termination_by sizeOf e
decreasing_by all_goals first | (have := Array.sizeOf_lt_of_mem arg.property; simp_wf; omega) | (simp_wf; omega)

/-- The selected storage starts at the last named place before indexing.
    Applying a lexical alias may itself introduce subscripts. -/
private def storage? (path : String → String) (source : Expr) : Option String := go source []
where
  go : Expr → List String → Option String
    | .name t, fs =>
      let place := path (".".intercalate (t.text :: fs))
      some (place.takeWhile (· != '['))
    | .field x f, fs => go x (f.text :: fs)
    | .index x .., _ | .window x .., _ => go x []
    | _,_ => none

/-- Resolve frame storage only. A reference can project fields
    under a different name, and a subscript can reach shared backing. -/
def Backing.inlineType? (b : Backing) (name : String) : Option String := do
  guard (!name.contains '[')
  if name.contains '.' then
    let root := name.takeWhile (· != '.')
    let some (.named ..) := (b.placeType? root).bind b.calls.storageType? | none
  b.placeType? name

/-- A projected scalar can accompany an active loan of a frame
    collection. Byte views need a separate proof for the backing bytes. -/
def Backing.frameScalar (b : Backing) (scalar : String → Bool) (resident : Bool) (source target : String) : Bool :=
  (b.inlineType? target).any scalar && (!target.contains '.' ||
    (resident && ((b.inlineType? source).bind b.calls.storageType?).any Core.Ty.owns))

private def interferes (scalar : String → Bool) (src : List String) : Option String → Bool
  | none => true
  | some target =>
    let dst := target.splitOn "."
    src.isPrefixOf dst || dst.isPrefixOf src || !scalar target

def touches (scalar : String → Bool) (src : List String) (edits : InputEdits) :=
  edits.toList.any fun (target,_) => interferes scalar src target

/-- If the storage test permits a loan, every recorded edit has a
    scalar home. No descendant of the home is under the selection. -/
theorem disjoint {b : Backing} {scalar : String → Bool} {src : String} {edits : InputEdits} {target : Option String}
    (ok : touches (b.frameScalar scalar resident src) (src.splitOn ".") edits = false) (hit : (target,index) ∈ edits.toList) :
    ∃ name ty, target = some name ∧ b.inlineType? name = some ty ∧ scalar ty ∧ ∀ leaf,
      List.IsPrefix (src.splitOn ".") leaf → ¬List.IsPrefix (name.splitOn ".") leaf := by
  have free : interferes (b.frameScalar scalar resident src) (src.splitOn ".") target = false := by
    simpa using List.any_eq_false.mp ok (target,index) hit
  cases target with
  | none => contradiction
  | some name =>
    simp only [interferes,Bool.or_eq_false_iff,Bool.not_eq_false'] at free
    have typed := (Bool.and_eq_true_iff.mp free.2).1
    cases decl : b.inlineType? name <;> simp [decl] at typed
    rename_i ty
    refine ⟨name,ty,rfl,decl,typed,?_⟩
    intro leaf left right
    rcases List.prefix_or_prefix_of_prefix left right with h | h
    · simpa [List.isPrefixOf_iff_prefix.mpr h] using free.1.1
    · simpa [List.isPrefixOf_iff_prefix.mpr h] using free.1.2

/-- A potentially mutable descriptor always needs a snapshot. A scalar
    edit in a disjoint subtree cannot replace the selected storage. -/
def affects {m} [Monad m] (path : String → String) (backing : Backing) (scalar : String → Bool) (resident : Bool)
    (call : Option Backing → Application m) (source index : Expr) : m Bool := do
  let some src := storage? path source | return true
  let parts := src.splitOn "."
  let held? := if resident then none else parts.head?.filter fun n => (backing.placeType? n).any scalar
  let edits ← visit path (call (some {backing with held?})) 0 {} index
  return touches (backing.frameScalar scalar resident src) parts edits

/-- Resolve hidden and forwarded operands in a nested call. The outer
    call's own edits and transfers happen at dispatch. -/
def collect {m} [Monad m] (path : String → String) (call : Application m)
    (args : Array Expr) : m InputEdits := do
  let mut edits : InputEdits := {}
  for i in [1:args.size] do
    let arg := args[i]!
    let e := match arg with
      | .unary t a => if t.text == "move" then a else arg
      | _ => arg
    edits ← visit path call i edits e
  return edits

/-- Editing a member also changes the value of its enclosing product. -/
def changesAfter (edits : InputEdits) (i : Nat) (place : String) : Bool :=
  edits.toList.any fun (target,j) => i < j && target.any fun n =>
    n == place || n.startsWith (place ++ ".") || place.startsWith (n ++ ".")

/-- A typed operand can update one cut while preserving a sibling cut.
    Unresolved callees end sharing. A constructor only runs its inputs. -/
def survivingCuts {m : Type → Type} [Monad m] {α : Type} (path : String → String)
    (call : Application m) (e : Expr)
    (cuts : Std.HashMap (String × Nat) α) : m (Std.HashMap (String × Nat) α) := do
  if cuts.isEmpty || !mayEdit e then return cuts
  let edits ← visit path call 1 {} e
  if edits.isEmpty then return cuts
  if edits.contains none then return {}
  return cuts.filter fun k _ => !edits.changesAfter 0 k.1

end InputEdits
end Vive.Surface.Frame
