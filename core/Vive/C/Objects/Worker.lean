-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Execution
import Vive.C.Scalar.DefinitionIndex
import Vive.C.Service.Body.Parser.Trampoline
import Vive.C.Views.Packed.Element

namespace Vive.C.Objects
open Scalar (Tokens Place)

structure Variable where
  ty : String
  name : String
  pointer : Bool
  constant : Bool
  deriving DecidableEq, Repr

def Variable.place (v : Variable) : Place := .declared v.name v.pointer

/-- The first declaration of a name must have the requested pointer form. -/
def Variable.lookup? (vs : List Variable) (p : Place) :=
  p.whole? fun id ptr => (vs.find? (·.name == id)).filter (·.pointer == ptr)

abbrev Worker := Scalar.Worker Tokens Variable

namespace Parser

private def binding (ts : Tokens) : Option (Variable × Tokens) := do
  let (readonly,ts) := match ts with | .name "const" :: rest => (true,rest) | _ => (false,ts)
  let .name ty :: ts := ts | none
  guard ((Scalar.CType.parse? ty).isSome || Scalar.Lexer.identifier ty)
  let ((id,ptr),ts) ← Scalar.Parser.declarator .restricted ts
  return (⟨ty,id,ptr,readonly⟩,ts)

def localBinding (ts : Tokens) : Option (Variable × Tokens) := do
  let (v,ts) ← binding ts
  if let .symbol "[" :: .number n :: .symbol "]" :: rest := ts then
    guard (!v.pointer && n > 0)
    return ({v with ty := s!"{v.ty}[{n}]"},rest)
  return (v,ts)

def declarations : Scalar.Parser.Declarations Variable where
  signature
    | .name "bool" :: ts | .name "int" :: ts => Scalar.Parser.functionHeadWith binding ts
    | _ => none
  locals := Scalar.Parser.localDeclsWith localBinding
  name := Variable.name

private def marked : Tokens → Bool
  | .name _ :: .symbol ":" :: _ => true
  | .symbol "}" :: _ => true
  | _ => false

/-- Retain a complete block up to the next label at the same level.
    Consult the statement reader only at a boundary outside balanced
    delimiters. A colon inside a conditional expression stays in its block. -/
@[specialize] def packetWith (accept : Tokens → Bool) (ts : Tokens) (rev : Tokens := [])
    (open_ : List String := []) (boundary := true) : Option (Tokens × Tokens) :=
  if boundary && open_.isEmpty && marked ts then some (rev.reverse,ts) else
  if boundary && open_.isEmpty && !accept ts then none else
  match ts with
  | [] => none
  | t :: rest =>
    let next stack edge := packetWith accept rest (t::rev) stack edge
    let close sym edge := if open_.head? == some sym then next open_.tail edge else none
    match t with
    | .symbol "(" => next (")" :: open_) false
    | .symbol ")" => close ")" false
    | .symbol ";" => next open_ true
    | .symbol "[" => next ("]" :: open_) false
    | .symbol "]" => close "]" false
    | .symbol "{" => next ("}" :: open_) false
    | .symbol "}" => close "}" true
    | _ => next open_ false

def packet (ts : Tokens) (rev : Tokens := []) (open_ : List String := []) (boundary := true) : Option (Tokens × Tokens) :=
  packetWith (fun _ => true) ts rev open_ boundary

/-- Joined workers share a definition with their thread functions.
    Consume every frame and trampoline before reading the labelled body. -/
private def body (text : String) : Option String := do
  unless text.startsWith "typedef " do return text
  let [helpers,worker] := text.splitOn "\n\nstatic inline" | none
  let (_,[]) ← Service.Body.Parser.trampolines (← Scalar.Lexer.tokenize helpers) | none
  return "static inline" ++ worker

def typedWorker (text : String) : Option (Bool × Worker) := do
  let tokens ← Views.Packed.tokens (← body text)
  let w ← Scalar.Parser.readTokens declarations (Scalar.Parser.labelled (fun _ ts => packet ts)) tokens
  return (tokens[2]? == some (.name "int"),w)

def worker (text : String) := (typedWorker text).map Prod.snd

end Parser

abbrev Index := Scalar.DefinitionIndex Parser.worker
def prepare (definitions : List String) : Index definitions := Scalar.DefinitionIndex.prepare Parser.worker definitions

def locate (definitions : List String) (symbol : String) :=
  (prepare definitions).get Scalar.Worker.name symbol

def blockAt (definitions : List String) (symbol label : String) : Option Tokens := do
  (← locate definitions symbol).fetch label

def commandAt (definitions : List String) (symbol label : String) (context : Context) : Option Command := do
  compile context (← Parser.fragment (← blockAt definitions symbol label))

def execAt (definitions : List String) (symbol label : String) (context : Context) (env : Inputs α) (m : Memory) :=
  (commandAt definitions symbol label context).bind (Command.exec env m)

end Vive.C.Objects
