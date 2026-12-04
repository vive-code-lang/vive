-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Execution
import Vive.C.Scalar.DefinitionIndex
import Vive.C.Views.Packed.Element

namespace Vive.C.Objects
open Scalar (Tokens Place)

structure Variable where
  ty : String
  name : String
  pointer : Bool
  constant : Bool
  deriving DecidableEq, Repr

def Variable.place (v : Variable) : Place := if v.pointer then .deref (.name v.name) else .name v.name

abbrev Worker := Scalar.Worker Tokens Variable

namespace Parser

private def binding (ts : Tokens) : Option (Variable × Tokens) := do
  let (readonly,ts) := match ts with | .name "const" :: rest => (true,rest) | _ => (false,ts)
  let .name ty :: ts := ts | none
  guard ((Scalar.CType.parse? ty).isSome || Scalar.Lexer.identifier ty)
  let (ptr,ts) := match ts with
    | .symbol "*" :: .name "VV_RESTRICT" :: rest | .symbol "*" :: .name "restrict" :: rest => (true,rest)
    | .symbol "*" :: rest => (true,rest)
    | rest => (false,rest)
  let .name id :: ts := ts | none
  guard (Scalar.Lexer.identifier id)
  return (⟨ty,id,ptr,readonly⟩,ts)

private def locals : Nat → Tokens → List Variable × Tokens
  | 0,ts => ([],ts)
  | n+1,ts => match binding ts with
    | some (v,.symbol ";" :: tail) =>
      let (vars,rest) := locals n tail
      (v::vars,rest)
    | _ => ([],ts)

def declarations : Scalar.Parser.Declarations Variable where
  signature
    | .name "bool" :: ts | .name "int" :: ts => Scalar.Parser.functionHeadWith binding ts
    | _ => none
  locals ts := locals ts.length ts
  name := Variable.name

private def delimiters (symbol : String) (open_ : List String) : Option (List String) :=
  match symbol with
  | "{" => some ("}" :: open_)
  | "[" => some ("]" :: open_)
  | "(" => some (")" :: open_)
  | "}" | "]" | ")" => if open_.head? == some symbol then some open_.tail else none
  | _ => some open_

private def marked : Tokens → Bool
  | .name _ :: .symbol ":" :: _ => true
  | .symbol "}" :: _ => true
  | _ => false

/-- Retain a complete block up to the next function-level label.
    Member loops and temporary scopes have balanced delimiters.
    A colon inside a conditional expression stays in its block. -/
def packet (ts : Tokens) (rev : Tokens := []) (open_ : List String := []) (boundary := true) : Option (Tokens × Tokens) := do
  if open_.isEmpty && boundary && marked ts then return (rev.reverse,ts)
  match ts with
  | [] => none
  | t :: rest =>
    let sym := match t with | .symbol k => k | _ => ""
    packet rest (t::rev) (← delimiters sym open_) (sym == ";" || sym == "}")

def typedWorker (text : String) : Option (Bool × Worker) := do
  let tokens ← Views.Packed.tokens text
  let w ← Scalar.Parser.parseWorkerAs declarations (fun ts => packet ts) text id (fun _ => some tokens)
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
