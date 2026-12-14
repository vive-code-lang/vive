-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Code
import Vive.C.Mapped.Worker.Typedefs
import Vive.C.Objects.Headers
import Vive.C.Objects.Machine.References

/-! Resolve C declarations to shapes, allocate the worker's cells in
declaration order and resolve each operand to its place in that frame.
An empty record reserves a cell for its unused byte. -/
namespace Vive.C.Callback.Workers

open Scalar (Place Tokens)

structure Layout where
  products : List (String × Nat)
  drops : List (String × String)
  references : Objects.Machine.References
  leadingWord : List (String × String)
  boxed : List (String × String)
  aggregates : Option (List (String × List Part)) := none
  unions : List (String × String) := []
  opaqueTypes : List String := []
  deriving Repr, DecidableEq

private def recordTokens (lines : List String) : Option Tokens := do
  guard (lines.head? == some "typedef struct {")
  let (pre,last::_) := lines.span (!·.startsWith "}") | none
  Scalar.Lexer.tokenize (String.intercalate "\n" (pre ++ [last]))

private def product (ts : Tokens) : Option (String × Nat) := do
  if let some [entry] := Mapped.Body.typedefsFromTokens ts then return entry
  let [.name "typedef",.name "struct",.symbol "{",.name "unsigned",.name "char",.name "unused",.symbol ";",
       .symbol "}",.name alias,.symbol ";"] := ts | none
  guard (Scalar.Lexer.identifier alias)
  return (alias,0)

private def boxed (ts : Tokens) : Option (String × String) := do
  let [.name "typedef",.name "struct",.symbol "{",.name inner,.name "f0",.symbol ";",
    .symbol "}",.name alias,.symbol ";"] := ts | none
  guard (Scalar.Lexer.identifier alias && Scalar.Lexer.identifier inner)
  return (alias,inner)

private def emptyDrop (lines : List String) : Option (String × String) := do
  guard (lines.head?.any (·.startsWith "static inline void "))
  let (pre,_::_) := lines.span (· != "}") | none
  let [.name "static",.name "inline",.name "void",.name alias,.symbol "(",.name ty,.symbol "*",
       .name id,.symbol ")",.symbol "{"] ← Scalar.Lexer.tokenize (String.intercalate "\n" pre) | none
  guard (Scalar.Lexer.identifier alias && Scalar.Lexer.identifier ty && Scalar.Lexer.identifier id)
  return (alias,ty)

private def entries (read : List String → Option α) : List String → List α
  | [] => []
  | s::ss => (read (s::ss)).toList ++ entries read ss

def layout (ds : List String) : Layout :=
  let blocks := ds.map (Source.splitFields · '\n')
  let leading := (blocks.flatMap Objects.Declarations.readHeader).filterMap fun d =>
    match d.form with
    | .record _ (f::_) => if f.type_ == "uint64_t" then some (d.name,f.name) else none
    | _ => none
  let records := blocks.flatMap (entries fun rows => (recordTokens rows).map fun ts => (product ts,boxed ts))
  let products := records.filterMap Prod.fst
  let wraps := (records.filterMap Prod.snd).filter fun (_,inner) => products.lookup inner == some 1
  let refs := blocks.flatMap Objects.Machine.referencesIn
  ⟨products,blocks.flatMap (entries emptyDrop),refs,leading,wraps,none,[],[]⟩

def Layout.target (l : Layout) (name : String) : Target :=
  if name == "uint64_t" then .word
  else if (l.leadingWord.lookup name).isSome || (l.products.lookup name).any (·>0) then .record name
  else .opaque name

def Layout.shape (l : Layout) (base : String) : Option Shape :=
  if base ∈ l.opaqueTypes then some (.whole base) else match base with
  | "uint64_t" => some .word
  | "vv_bytes" => some .bytes
  | "vv_slice" => some .slice
  | "vv_buffer" => if l.aggregates.isSome then some .buffer else none
  | alias => (l.products.lookup alias).map (.record alias) <|> (l.boxed.lookup alias).map (.box alias) <|>
      ((l.aggregates.getD []).lookup alias).map (.aggregate alias) <|>
      (l.unions.lookup alias).map (.tagged alias) <|>
      (l.references.lookup alias).map fun t => .ref alias (l.target t)

def Formal.place (v : Formal) : Place := if v.ty.pointer then .deref (.name v.name) else .name v.name

structure Object where
  shape : Shape
  start : Nat
  mutable_ : Bool
  firstMember : Option String
  deriving Repr, DecidableEq

def Object.member (obj : Object) (id : String) : Option Object := do
  if let .box _ inner := obj.shape then
    guard (id == "f0")
    return {obj with shape := .record inner 1}
  if let .aggregate _ fields := obj.shape then
    let k ← memberIndex? id
    let part ← fields[k]?
    let offset := ((fields.take k).map Part.width).sum
    let shape := match part with | .buffer => Shape.buffer | .word => .word | .whole name => .whole name
    return ⟨shape,obj.start+offset,obj.mutable_,none⟩
  let .record _ n := obj.shape | none
  if n == 0 && id == "unused" then return {obj with shape := .unused}
  let i ← match obj.firstMember with
    | some first => if id == first then some 0 else none
    | none => memberIndex? id
  guard (i < n)
  return ⟨.word,obj.start+i,obj.mutable_,none⟩

abbrev Frame := List (Place × Object)

def allocate (l : Layout) (base : Nat) : List Formal → Option Frame
  | [] => some []
  | v::rest => do
    let shape ← l.shape v.ty.base
    let first := match shape with | .ref _ (.record name) => l.leadingWord.lookup name | _ => none
    return (Formal.place v,⟨shape,base,!v.ty.immutable,first⟩) :: (← allocate l (base+shape.width) rest)

/-- The end of the last object in a frame allocated from zero. -/
def Frame.extent (frame : Frame) : Nat :=
  match frame.getLast? with
  | none => 0
  | some (_,obj) => obj.start + obj.shape.width

def Object.referent (v : Object) : Option Object :=
  match v.shape with
  | .ref _ .word => some ⟨.word,v.start,false,none⟩
  | .ref _ (.record alias) => some ⟨.record alias 1,v.start,false,v.firstMember⟩
  | _ => none

def object (vars : Frame) : Place → Option Object
  | .field p id => do (← object vars p).member id
  | .deref base => vars.lookup (.deref base) <|> (object vars base).bind Object.referent
  | p => vars.lookup p

def modes (l : Layout) (params : List Formal) : Option (List Mode) :=
  params.mapM fun p => do
    let shape ← l.shape p.ty.base
    if shape matches .ref .. then guard (p.ty.immutable && !p.ty.pointer)
    return ⟨shape,p.ty.pointer⟩

def endpoint (l : Layout) (p : Signature) :=
  modes l ([p.receiver] ++ p.params ++ [⟨stageType,p.output⟩])

def actual (vars : Frame) (a : Scalar.Actual) : Option Actual := do
  let (obj,ptr) ← match object vars a.place with
    | some o => some (o,a.pointer)
    | none => if a.pointer then none else (object vars (.deref a.place)).map (·,true)
  guard (!ptr || obj.mutable_)
  return ⟨⟨obj.shape,ptr⟩,obj.start⟩

/-- Only restricted pointer arguments reserve cells across the call. -/
def separate (args : List Actual) :=
  allDistinct (args.flatMap fun a => if a.mode.pointer then List.range' a.start a.mode.shape.width else [])

end Vive.C.Callback.Workers
