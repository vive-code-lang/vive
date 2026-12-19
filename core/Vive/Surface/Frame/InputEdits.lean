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
  if name == "." then return true
  return !(← bound name) && (shapes.numericName? types name).isSome

/-- Visit calls and moves in operand order. A call under an index
    can be a byte selector. Infix prefixes use the expression stack. -/
@[specialize] private def effects {m} [Monad m] (call : Bool → Token → Array Expr → m Unit)
    (move : Expr → m Unit) (e : Expr) (indexed := false) : m Unit := do
  match e with
  | .call t args =>
    call indexed t args
    for arg in args do effects call move arg
  | .unary op a =>
    if op.text == "move" then move a
    effects call move a
  | .field a _ => effects call move a
  | .index a _ b => effects call move a true *> effects call move b
  | .binary op a b =>
    Expr.foldInfix (fun _ => true) op a b (fun arg _ => effects call move arg) fun _ _ _ _ right => right
  | .window a _ b c => effects call move a *> effects call move b *> effects call move c
  | _ => pure ()

@[specialize] private def writes {m} [Monad m] (builtin : Token → Nat → m Bool) (e : Expr) : m Bool := do
  let call (_ : Bool) (t : Token) (args : Array Expr) : OptionT m Unit := do
    unless t.role matches .integer _ do guard (← liftM (builtin t args.size))
  return (← (effects call (fun _ => failure) e).run).isNone

/-- Loan decisions keep every call, even a numeric conversion. -/
def mayEdit (e : Expr) := Id.run (writes (fun _ _ => pure false) e)

/-- Only inputs before the last possible edit need early reads.
    Zero has no predecessor, so it also represents no later edits. -/
@[inline] def lastEditM [Monad m] (xs : Array α) (edits : α → m Bool) : m Nat :=
  go xs.size (Nat.le_refl _)
where
  @[specialize] go (n : Nat) (h : n ≤ xs.size) : m Nat := do
    match n with
    | j+2 => if ← edits xs[j+1] then return j+1 else go (j+1) (by omega)
    | _ => return 0

@[inline] def lastEdit (xs : List α) (edits : α → Bool) :=
  Id.run (lastEditM xs.toArray edits)

def RecordShapes.editsInput {m} [Monad m] (shapes : RecordShapes) (types : TypeNames) (e : Expr)
    (resolve : Token → m String) (declared : String → Bool) : m Bool :=
  let bound := fun t name => do return (← resolve t) != name || declared name
  writes (fun t => shapes.numericBuiltin types (bound t) t.text) e

def Callables.abstractInput (s : Callables) (ty : String) : Bool :=
  !s.parameters.isEmpty && (s.parameters.contains ty ||
    (ty.endsWith ">" && s.storageType? ty matches some (.var _)))

/-- Last operand editing a place directly or editing one of its fields. -/
structure InputEdits where
  direct : Std.HashMap (Option String) Nat := {}
  descendants : Std.HashMap String Nat := {}

namespace InputEdits

/-- A slot allocated by the operand already holds its value. Only
    earlier places may need a snapshot before a later edit. -/
@[inline] def capture {m} [Monad m] (slots : m (Array (String × String)))
    (value : m String) (later : Bool) : m (String × Bool) := do
  unless later do return (← value, false)
  let start := (← slots).size
  let src ← value
  return (src, ((← slots)[start:].findRev? (·.1 == src)).isNone)

/-- The selected storage starts at the last named place before indexing.
    Applying a lexical alias may itself introduce subscripts. -/
private def storage? (path : String → String) (source : Expr) : Option String := go source []
where
  go : Expr → List String → Option String
    | .name t, fs =>
      let place := path (if fs.isEmpty then t.text else ".".intercalate (t.text :: fs))
      some (place.takeWhile (· != '['))
    | .field x f, fs => go x (f.text :: fs)
    | .index x .., _ | .window x .., _ => go x []
    | _,_ => none

private def parents (place : String) : List String :=
  if !place.contains '.' then [] else
    (place.foldl (fun (pos,ps) c =>
      (pos + c, if c == '.' then place.extract 0 pos :: ps else ps)) ((0 : String.Pos),[])).2

/-- Inputs arrive in order, so the next index replaces each earlier one. -/
private def insert (edits : InputEdits) (target : Option String) (i : Nat) : InputEdits :=
  let ancestors := target.elim [] parents
  {direct := edits.direct.insert target i, descendants := ancestors.foldl (fun xs p => xs.insert p i) edits.descendants}

/-- Editing an ancestor or descendant changes this place. Sibling fields are disjoint. -/
def changesAfter (edits : InputEdits) (i : Nat) (place : String) : Bool :=
  let changed p := i < edits.direct.getD (some p) 0
  !edits.direct.isEmpty && (changed place || i < edits.descendants.getD place 0 || (parents place).any changed)

/-- Dispatch follows every value read. Include transfers and captured places. -/
def editSlots (path : String → String) (args : Array Expr)
    (hidden : List (String × CallMode)) : InputEdits := Id.run do
  let mut slots : InputEdits := {}
  for a in args do
    if let .unary t place := a then
      if t.text == "edit" || t.text == "move" then
        if let some n := storage? path place then slots := insert slots (some n) 1
  for (n,m) in hidden do
    if m matches .edit | .take then slots := insert slots (some n) 1
  return slots

def savedRead (edits : InputEdits) (place : String) : Bool :=
  edits.changesAfter 0 place

/-- A place-only logical frame still reads values before the callee's edits. -/
def frameConflict (c : Callable) (args : List α) (operand : α → CallOperand)
    (path : String → String) (hidden : List (String × CallMode)) : Bool := Id.run do
  unless c.logical do return false
  let mut grants := editSlots path #[] hidden
  for arg in args, field in c.frame.entry do
    let .slot f := field | continue
    let .place n := operand arg | continue
    if c.mode f matches .edit | .take then grants := insert grants (some (path n)) 1
  if grants.direct.isEmpty then return false
  for arg in args, field in c.frame.entry do
    let .slot f := field | continue
    let .place n := operand arg | continue
    if (c.mode f matches .read | .value) && savedRead grants (path n) then return true
  return false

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
        (arg matches .call ..) || (storage? path arg).any exposed) then return [none]
  let mut out := []
  for (f,arg) in c.inputs.zip args do
    -- A nested physical result call detaches bare values. Windows still lend their backing.
    if !c.logical && backing?.isNone && !(arg matches .unary .. | .window ..) then continue
    if (c.mode f matches .edit | .take | .frame) || backing?.any (·.writable c.typeParams f.type) then
      let place := match arg with
        | .unary t e => if t.text == "edit" || t.text == "move" then e else arg
        | _ => arg
      out := storage? path place :: out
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
    (index : Nat) (edits : InputEdits) (e : Expr) : m InputEdits := do
  let invoke (indexed : Bool) (t : Token) (args : Array Expr) : StateT InputEdits m Unit := do
    let targets ← liftM (call indexed t args)
    modify fun acc => targets.foldl (fun out n => insert out n index) acc
  let move := fun arg => modify (fun xs : InputEdits => insert xs (storage? path arg) index)
  return (← (effects invoke move e).run edits).2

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
  edits.direct.toList.any fun (target,_) => interferes scalar src target

/-- If the storage test permits a loan, every recorded edit has a
    scalar home. No descendant of the home is under the selection. -/
theorem disjoint {b : Backing} {scalar : String → Bool} {src : String} {edits : InputEdits} {target : Option String}
    (ok : touches (b.frameScalar scalar resident src) (src.splitOn ".") edits = false) (hit : (target,index) ∈ edits.direct.toList) :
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

/-- A typed operand can update one cut while preserving a sibling cut.
    Unresolved callees end sharing. A constructor only runs its inputs. -/
def survivingCuts {m : Type → Type} [Monad m] {α : Type} (path : String → String)
    (call : Application m) (e : Expr)
    (cuts : Std.HashMap (String × Nat) α) : m (Std.HashMap (String × Nat) α) := do
  if cuts.isEmpty || !mayEdit e then return cuts
  let edits ← visit path call 1 {} e
  if edits.direct.isEmpty then return cuts
  if edits.direct.contains none then return {}
  return cuts.filter fun k _ => !edits.changesAfter 0 k.1

end InputEdits
end Vive.Surface.Frame
