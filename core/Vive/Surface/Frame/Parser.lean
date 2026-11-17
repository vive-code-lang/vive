-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Syntax
import Vive.Surface.Frame.Operands
import Vive.Surface.Frame.Projection

namespace Vive.Surface.Frame

structure MatchContext where
  subject : String
  doneLabel : String
  nextLabel : String
  fallback : Option String := none
  literals : Option (Array Nat) := some #[]
  arms : Nat := 0
  deriving Inhabited

inductive WordArithmetic where
  | checked | wrapping
  deriving BEq, Inhabited

structure LogicalExits where
  qualifier : String := ""
  floatParam : Option String := none
  arithmetic : WordArithmetic := .checked
  success : List String
  failure : List String
  clearSuccess : List String
  clearFailure : List String
  readOnly : List String
  deriving Inhabited

structure Callable where
  typeParams : List String
  frame : Source.Signature
  edits : Option (List String)
  consumed : List String := []
  outputs : Option (List String) := none
  deriving Inhabited

def Callable.freshOn (c : Callable) (exit_ : Source.Exit) :=
  let live := c.frame.exitFields exit_ |>.map fun field => (field.splitOn ":").head!
  c.frame.formals.filter fun f => !f.live && live.contains f.name

/-- A temporary returned view acquires its loan from the call edge. Anchored
    records additionally name the caller's root in their storage type. -/
def callPlaceType (spelling : String) (actual : String → String) : String := Id.run do
  let [head,roots] := spelling.splitOn "@" | return spelling
  if head.startsWith "ref<" || head.startsWith "slice<" || ["bytes","mutbytes","span"].contains head then return head
  let root := fun n => ((actual n).splitOn ".").head!
  let mapped := (roots.splitOn "&").map fun group => String.intercalate "|" ((group.splitOn "|").map root)
  return head ++ "@" ++ String.intercalate "&" mapped

/-- Source result order is independent of where the caller ABI stores the
    results. Physical declarations keep their established vacant-place order. -/
def Callable.successResults (c : Callable) : List Source.Formal :=
  match c.outputs with
  | none => c.freshOn c.frame.ok
  | some names =>
    let formals := Std.HashMap.ofList (c.frame.formals.map fun f => (f.name,f))
    names.filterMap (fun n => formals[n]?)

abbrev Callables := Std.HashMap String Callable

/-- Immutable literal tables, with the endpoint table when rows are declared. -/
abbrev Tables := Std.HashMap String (Option String)

structure OpenRecord where
  root : String
  parts : List String
  consume : Bool
  deriving Inhabited

def OpenRecord.pack (r : OpenRecord) := ["pack",r.root] ++ r.parts

structure PlaceTypes where
  named : Std.HashMap String String := {}
  defaultType : Option String := none
  deriving Inhabited

def PlaceTypes.lookup (p : PlaceTypes) (name : String) := p.named[name]? <|> p.defaultType

structure State where
  placeTypes : PlaceTypes := {}
  calls : Callables := {}
  tables : Tables := {}
  matchStack : List MatchContext := []
  matchGuards : Std.HashMap Nat (Array Source.Line) := {}
  logical : Option LogicalExits := none
  shapes : RecordShapes := {}
  opened : List OpenRecord := []
  projections : Std.HashMap String String := {}
  cursor : Cursor
  signature : Source.Signature
  file : Option String
  lines : Array Source.Line := #[]
  locals : Array String := #[]
  bindings : Std.HashMap String String := {}
  types : Std.HashMap String String := {}
  inferredAt : Std.HashMap String Nat := {}
  scopedWords : Array String := #[]
  scope : Std.HashSet String := {}
  nested : Bool := false
  reserved : Std.HashSet String := {}
  loopTargets : List (String × String) := []
  failureLabel : String := ""
  recoveryLabel : Option (String × Nat) := none
  retryLabel : Option String := none
  cleanups : Std.HashMap (List String) String := {}
  cleanupBodies : Array (String × List OpenRecord × String) := #[]
  serial : Nat := 0

abbrev Compile := Pass State

@[inline] def syntaxP (p : Parse α) : Compile α := fun st =>
  match p st.cursor with
  | .ok a c => .ok a {st with cursor := c}
  | .error e _ => .error e st

@[inline] def peek := syntaxP Surface.peek
@[inline] def peekAt (n : Nat) := syntaxP (Surface.peekAt n)
@[inline] def take := syntaxP Surface.take
@[inline] def expect (s : String) := syntaxP (Surface.expect s)
@[inline] def accept (s : String) := syntaxP (Surface.accept s)
def problem (t : Token) (msg : String) : Compile α := syntaxP (Surface.syntaxError t msg)

def emit (site : Site) (words : List String) : Compile Unit := do
  let st ← get
  if words.getLast? == some "?" && (st.recoveryLabel.isSome || !st.opened.isEmpty || !st.failureLabel.isEmpty) then
    let (target,keep) := st.recoveryLabel.getD (st.failureLabel,0)
    let opened := st.opened.take (st.opened.length-keep)
    if opened.isEmpty then
      modify fun s => {s with lines := s.lines.push ⟨site.line,words.dropLast ++ ["else",target],s.file,site.column⟩}
      return
    let key := target :: opened.flatMap fun r => r.root :: r.parts
    let (label,st) := match st.cleanups[key]? with
      | some label => (label,st)
      | none => Id.run do
        let mut i := st.serial
        while st.reserved.contains s!"_frame{i}" do i := i+1
        let label := s!"_frame{i}"
        let next := {st with
          serial := i+1
          cleanups := st.cleanups.insert key label
          cleanupBodies := st.cleanupBodies.push (label,opened,target)}
        return (label,next)
    set {st with lines := st.lines.push ⟨site.line,words.dropLast ++ ["else",label],st.file,site.column⟩}
    return
  modify fun s => {s with lines := s.lines.push ⟨site.line,words,s.file,site.column⟩}

def emitFailure (site : Site) : Compile Unit := do
  let st ← get
  let (target,keep) := st.recoveryLabel.getD (st.failureLabel,0)
  for record in st.opened.take (st.opened.length-keep) do emit site record.pack
  if target.isEmpty then emit site ["return","err"] else emit site ["jump",target]

private def fresh : Compile String := do
  let st ← get
  let mut i := st.serial
  while st.reserved.contains s!"_frame{i}" do i := i+1
  modify fun s => {s with serial := i+1}
  return s!"_frame{i}"

def freshLabel := fresh

private def localSlot (name ty : String) : Compile Unit := do
  let word := if ty.isEmpty then name else name ++ ":" ++ ty
  modify fun st => {st with locals := st.locals.push word, types := st.types.insert name ty}

def freshSlot (ty : String) : Compile String := do
  let n ← fresh
  localSlot n ty
  return n

def freshWord := freshSlot "word"

def declare (name : Token) (ty : String) : Compile String := do
  let st ← get
  if st.scope.contains name.text then problem name s!"duplicate local '{name.text}'"
  let n ← if st.nested || st.types.contains name.text then fresh else pure name.text
  localSlot n ty
  modify fun s => {s with
    bindings := s.bindings.insert name.text n
    scope := s.scope.insert name.text
    cursor := {s.cursor with placeNames := s.cursor.placeNames.insert name.text}}
  return n

def resolve (name : String) : Compile String := return (← get).bindings.getD name name

def placeType (name : String) : Compile (Option String) := do
  return (← get).types[← resolve name]?

/-- A finite floating family is checked at both native precisions by Core. -/
def isFloatType (ty : String) : Compile Bool := do
  return ty == "f32" || ty == "f64" || (← get).logical.bind (·.floatParam) == some ty

/-- A short procedure name resolves in the active namespace before the enclosing
    module. Preserve explicit type arguments and already qualified targets. -/
def callTarget (name : String) : Compile String := do
  let st ← get
  let some scope := st.logical | return name
  if scope.qualifier.isEmpty then return name
  let stem := (name.splitOn "<").head!
  if !stem.startsWith scope.qualifier && st.calls.contains (scope.qualifier ++ stem) then
    return scope.qualifier ++ name
  return name

def lookupCall (t : Token) : Compile (Option Callable) := do
  let st ← get
  let t := {t with text := ← callTarget t.text}
  if let some c := st.calls[t.text]? then return some c
  if !t.text.contains '<' then return none
  let (key,args) ← liftM <| Core.typeApplication t.text
  let some c := st.calls[key]? | return none
  unless args.length == c.typeParams.length do problem t "wrong number of call type arguments"
  let bindings := c.typeParams.zip args
  let entry ← c.frame.entry.mapM fun
    | .slot f => do
      let type ← f.type.mapM fun ty => do
        let parts := ty.splitOn "@"
        let actual ← liftM <| specializeType bindings parts.head!
        pure (String.intercalate "@" (actual :: parts.tail!))
      pure (Source.Field.slot {f with type})
    | other => pure other
  return some {c with typeParams := [], frame := {c.frame with entry}}

def withScope (action : Compile α) : Compile α := do
  let st ← get
  modify fun s => {s with scope := {},nested := true}
  let result ← action
  modify fun s => Id.run do
    let mut scope := st.scope
    let mut names := st.cursor.placeNames
    for i in [st.scopedWords.size:s.scopedWords.size] do
      scope := scope.erase s.scopedWords[i]!
      names := names.erase s.scopedWords[i]!
    return {s with
    bindings := st.bindings
    scope
    nested := st.nested
    recoveryLabel := st.recoveryLabel
    cursor := {s.cursor with placeNames := names}}
  return result

/-- Only the base and index/count slots of a window are local references.
    Field paths and type arguments otherwise preserve their source spelling. -/
def resolveArgument (s : String) : Compile String := do
  if let some projected := (← get).projections[s]? then return projected
  if let [base,rest] := s.splitOn "[" then
    if rest.endsWith "]" then
      let indexes ← (rest.dropRight 1 |>.splitOn ",").mapM resolve
      return (← resolve base) ++ "[" ++ String.intercalate "," indexes ++ "]"
  return ← resolve s

def wordsUntil (stops : List String) : Compile String := syntaxP <| parseWord stops

def name : Compile Token := do
  let t ← take
  let s := symbolText t
  unless Identifier.valid s (allowHyphen := true) do problem t "expected a place or label name"
  return {t with text := s}

def arguments : Compile (List String) := syntaxP parseArguments

end Vive.Surface.Frame
