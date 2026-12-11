-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Form
import Vive.C.Scalar.Lexer
import Vive.Core.IR.Object

namespace Vive.C.Objects
namespace Declarations
open Scalar (Tokens)

structure Declaration where
  name : String
  form : Form
  geometry : Core.ObjectShape.Layout
  deriving Repr

abbrev Registry := List Declaration

def lookup (registry : Registry) (name : String) := registry.find? (·.name == name)

namespace Parser

private def fields (ordinal : Nat) (tokens : Tokens) : Option (List Field × Tokens) :=
  match tokens with
  | .name "union" :: .symbol "{" :: .name ty :: .name primary :: .symbol ";" ::
    .name alt :: .name alias :: .symbol ";" :: .symbol "}" :: .symbol ";" :: rest => do
    guard (ty == alt && primary == "f" ++ toString ordinal && alias.startsWith "field_")
    let (fs,ts) ← fields (ordinal+1) rest
    return (⟨ty,.indexed (alias.drop 6)⟩ :: fs,ts)
  | .name ty :: .name name :: .symbol ";" :: rest => do
    let (fs,ts) ← fields (ordinal+1) rest
    return (⟨ty,.named name⟩ :: fs,ts)
  | _ => some ([],tokens)

def align (tokens : Tokens) : Nat × Tokens :=
  match tokens with
  | .name "__attribute__" :: .symbol "(" :: .symbol "(" :: .name "aligned" :: .symbol "(" ::
    .number n :: .symbol ")" :: .symbol ")" :: .symbol ")" :: rest => (n,rest)
  | _ => (1,tokens)

private def record (tokens : Tokens) : Option (List Field × Tokens) :=
  match tokens with
  | .name "unsigned" :: .name "char" :: .name "unused" :: .symbol ";" :: rest => some ([],rest)
  | _ => do
    let (fs,rest) ← fields 0 tokens
    guard (!fs.isEmpty)
    return (fs,rest)

def form : Tokens → Option (Form × String)
  | .name "typedef" :: .name "struct" :: ts => do
    let (n,.symbol "{" :: ts) := align ts | none
    let (f,tail) ← match ts with
      | .name ty :: .name "data" :: .symbol "[" :: .number count :: .symbol "]" :: .symbol ";" :: rest => do
        guard (n == 1)
        some (Form.array ty count,rest)
      | _ => do
        let (fs,rest) ← record ts
        some (Form.record n fs,rest)
    let [.symbol "}",.name name,.symbol ";"] := tail | none
    guard (Scalar.Lexer.identifier name)
    return (f,name)
  | _ => none

inductive Metric where
  | size | alignment | offset (field : String)
  deriving DecidableEq, Repr

def diagnostic := ", \"Vive C object layout\");"

private def metric (name : String) : Tokens → Option Metric
  | [.name op,.symbol "(",.name ty,.symbol ")"] => do
    guard (ty == name)
    if op == "sizeof" then return .size
    guard (op == "alignof")
    return .alignment
  | [.name "offsetof",.symbol "(",.name ty,.symbol ",",.name field,.symbol ")"] => do
    guard (ty == name)
    return .offset field
  | _ => none

def assertion (name : String) (line : String) : Option (Metric × Nat) := do
  guard (line.endsWith diagnostic)
  let .name assert_ :: .symbol "(" :: ts ← Scalar.Lexer.tokenize (line.dropRight diagnostic.length) | none
  guard (assert_ == "static_assert")
  let .number n :: .symbol "==" :: rest := ts.reverse | none
  return (← metric name rest.reverse,n)

/-- Compare the offset assertions with the declared fields in one pass. -/
private def properties (f : Form) : List Metric :=
  .size :: .alignment :: match f with
    | .array .. => []
    | .record _ fields => fields.mapIdx fun i field => .offset (field.spelling.field i)

def metrics (f : Form) (l : Core.ObjectShape.Layout) : List (Metric × Nat) :=
  (properties f).zip (l.size :: l.alignment :: l.offsets)

def geometry (f : Form) (name : String) (lines : List String) : Option Core.ObjectShape.Layout := do
  let tests ← lines.mapM (assertion name)
  if tests.map Prod.fst = properties f then
    match tests.map Prod.snd with
    | size :: align :: offsets => some ⟨size,align,offsets⟩
    | _ => none
  else none

theorem geometry_spec (h : geometry f name rows = some l) :
    rows.mapM (assertion name) = some (metrics f l) := by
  unfold geometry at h
  obtain ⟨tests,parsed,layout⟩ := Option.bind_eq_some.mp h
  split at layout <;> try contradiction
  rename_i names
  split at layout <;> try contradiction
  rename_i n a os values
  cases layout
  simp [metrics, ← names, ← values, List.zip_map', parsed]

end Parser
end Declarations

end Vive.C.Objects
