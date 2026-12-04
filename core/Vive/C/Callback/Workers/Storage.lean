-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Image
import Vive.C.Mapped.Worker.Products
import Vive.C.Objects.Machine.References

/-! Read the generated private record declarations and empty drop functions. In a worker frame a scalar or descriptor has one cell. Each member of a word record has its own cell. The unused byte of an empty record is kept separate from word cells. -/
namespace Vive.C.Callback.Workers

open Scalar (Place Tokens)

inductive Part where
  | word | buffer | whole (name : String)
  deriving Repr, DecidableEq

def Part.width : Part → Nat | .buffer => 3 | _ => 1

structure Layout where
  products : List (String × Nat)
  drops : List (String × String)
  references : Objects.Machine.References
  leadingWord : List String
  boxed : List (String × String)
  aggregates : Option (List (String × List Part)) := none
  unions : List (String × String) := []
  opaqueTypes : List String := []
  deriving Repr, DecidableEq

private def product (lines : List String) : Option (String × Nat) := do
  guard (lines.head? == some "typedef struct {")
  let (pre,last::_) := lines.span (!·.startsWith "}") | none
  let part := String.intercalate "\n" (pre ++ [last])
  if let some [entry] := Mapped.Body.typedefs part then return entry
  let [.name "typedef",.name "struct",.symbol "{",.name "unsigned",.name "char",.name "unused",.symbol ";",
       .symbol "}",.name alias,.symbol ";"] ← Scalar.Lexer.tokenize part | none
  guard (Scalar.Lexer.identifier alias)
  return (alias,0)

private def boxed (lines : List String) : Option (String × String) := do
  guard (lines.head? == some "typedef struct {")
  let (pre,last::_) := lines.span (!·.startsWith "}") | none
  let [.name "typedef",.name "struct",.symbol "{",.name inner,.name "f0",.symbol ";",
    .symbol "}",.name alias,.symbol ";"] ← Scalar.Lexer.tokenize (String.intercalate "\n" (pre ++ [last])) | none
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
  let blocks := ds.map (·.splitOn "\n")
  let leading := (Objects.Declarations.registry ds).filterMap fun d =>
    match d.form with
    | .record _ (f::_) => if f.type_ == "uint64_t" then some d.name else none
    | _ => none
  let products := blocks.flatMap (entries product)
  let wraps := (blocks.flatMap (entries boxed)).filter fun (_,inner) => products.lookup inner == some 1
  ⟨products,blocks.flatMap (entries emptyDrop),Objects.Machine.references ds,leading,wraps,none,[],[]⟩

/-- Supported referent observations. For a record, only its first
    uint64_t member is read. A separate opaque item is passed but
    never dereferenced. -/
inductive Target where
  | word
  | record (name : String)
  | opaque (name : String)
  deriving Repr, DecidableEq

def Layout.target (l : Layout) (name : String) : Target :=
  if name == "uint64_t" then .word
  else if l.leadingWord.contains name || (l.products.lookup name).any (·>0) then .record name
  else .opaque name

inductive Shape where
  | word
  | bytes
  | record (alias : String) (members : Nat)
  | buffer
  | aggregate (alias : String) (parts : List Part)
  | whole (alias : String)
  | tagged (alias payload : String)
  | box (alias inner : String)
  | ref (alias : String) (target : Target)
  | slice
  | unused
  deriving Repr, DecidableEq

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

def Shape.width : Shape → Nat
  | .buffer => 3
  | .aggregate _ fields => (fields.map Part.width).sum
  | .slice | .tagged .. => 2
  | .record _ n => max 1 n
  | _ => 1

def Formal.place (v : Formal) : Place := if v.ty.pointer then .deref (.name v.name) else .name v.name

structure Object where
  shape : Shape
  start : Nat
  mutable_ : Bool
  deriving Repr, DecidableEq

def Object.member (obj : Object) (id : String) : Option Object := do
  if let .box _ inner := obj.shape then
    guard (id == "f0")
    return {obj with shape := .record inner 1}
  if let .aggregate _ fields := obj.shape then
    let k ← (id.drop 1).toNat?
    guard (id == Mapped.Body.memberName k)
    let part ← fields[k]?
    let offset := ((fields.take k).map Part.width).sum
    let shape := match part with | .buffer => Shape.buffer | .word => .word | .whole name => .whole name
    return ⟨shape,obj.start+offset,obj.mutable_⟩
  let .record _ n := obj.shape | none
  if n == 0 && id == "unused" then return {obj with shape := .unused}
  let i ← (id.drop 1).toNat?
  guard (i < n && id == Mapped.Body.memberName i)
  return ⟨.word,obj.start+i,obj.mutable_⟩

abbrev Frame := List (Place × Object)

def allocate (l : Layout) (base : Nat) : List Formal → Option Frame
  | [] => some []
  | v::rest => do
    let shape ← l.shape v.ty.base
    return (Formal.place v,⟨shape,base,!v.ty.immutable⟩) :: (← allocate l (base+shape.width) rest)

def Object.referent (v : Object) : Option Object :=
  match v.shape with
  | .ref _ .word => some ⟨.word,v.start,false⟩
  | .ref _ (.record alias) => some ⟨.record alias 1,v.start,false⟩
  | _ => none

def object (vars : Frame) : Place → Option Object
  | .field p id => do (← object vars p).member id
  | .deref base => vars.lookup (.deref base) <|> (object vars base).bind Object.referent
  | p => vars.lookup p

structure Mode where
  shape : Shape
  pointer : Bool
  deriving Repr, DecidableEq

structure Actual where
  mode : Mode
  start : Nat
  deriving Repr, DecidableEq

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

/-- The enclosing value provides the initial cell of each field.
    A restricted actual reserves its entire range. -/
def Actual.cells (v : Actual) := (List.range v.mode.shape.width).map (fun i => (v.mode.pointer,v.start+i))
def width (args : List Mode) := (args.map (·.shape.width)).sum
def addresses (args : List Actual) := args.flatMap Actual.cells
def separate (args : List Actual) := decide (((addresses args).filter Prod.fst).map Prod.snd).Nodup

end Vive.C.Callback.Workers
