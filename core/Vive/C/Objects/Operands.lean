-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Syntax

namespace Vive.C.Objects
namespace Parser
open Scalar (Tokens Expr Place)

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def operand (ts : Tokens) := Scalar.Parser.head (2*ts.length+1) {} ts

def exterior (ts : Tokens) : Option (Place × Tokens) := do
  let (.load (.outer p),rest) ← operand ts | none
  return (p,rest)

def field (name : String) (ts : Tokens) : Option (Place × Tokens) := do
  let (.field p key,rest) ← exterior ts | none
  guard (key == name)
  return (p,rest)

private def suffix (x : Path) : Reader Path
  | .symbol "[" :: .name i :: .symbol "]" :: ts => do
    let .member p "data" := x | none
    suffix (.index p i) ts
  | .symbol "." :: .name id :: ts => suffix (.member x id) ts
  | ts => some (x,ts)

def path (ts : Tokens) : Option (Path × Tokens) := do
  let (p,rest) ← exterior ts
  suffix (.ofPlace p) rest

private def addressOf : Reader Path
  | .symbol "&" :: .symbol "(" :: ts => do
    let (p,.symbol ")" :: ts) ← path ts | none
    return (p,ts)
  | .symbol "&" :: ts => path ts
  | _ => none

private def delta : Reader (List Delta)
  | .symbol "+" :: .number off :: ts => do
    guard (off < 2^63)
    let (rest,ts) ← delta ts
    return (.offset off :: rest,ts)
  | .symbol "+" :: .name i :: .symbol "*" :: .number stride :: ts => do
    guard (stride < 2^63)
    let (rest,ts) ← delta ts
    return (.stride i stride :: rest,ts)
  | ts => some ([],ts)

def location (ts : Tokens) : Option (Location × Tokens) := do
  let (p,.symbol "+" :: ts) ← field "data" ts | none
  let (idx,.symbol "*" :: .name "sizeof" :: .symbol "(" :: .name ty :: .symbol ")" :: ts) ← operand ts | none
  let (add,ts) ← delta ts
  return (⟨⟨p,idx⟩,ty,add⟩,ts)

def move : Reader Move
  | .name "memcpy" :: .symbol "(" :: ts => do
    let (load,member,loc,ts) ← match ts with
      | .symbol "&" :: _ => do
        let (member,.symbol "," :: ts) ← addressOf ts | none
        let (loc,ts) ← location ts
        some (true,member,loc,ts)
      | _ => do
        let (loc,.symbol "," :: ts) ← location ts | none
        let (member,ts) ← addressOf ts
        some (false,member,loc,ts)
    let .symbol "," :: .name "sizeof" :: .symbol "(" :: ts := ts | none
    let (width,.symbol ")" :: .symbol ")" :: .symbol ";" :: ts) ← path ts | none
    return (⟨load,loc,member,width⟩,ts)
  | _ => none

/-- Read an unsigned constant or the expression used for a negative
    bound. The latter is well-defined for the minimum signed word. -/
def limit : Reader Int
  | .name "UINT64_C" :: .symbol "(" :: .number n :: .symbol ")" :: rest => do
    guard (n < 2^64)
    return (Int.ofNat n,rest)
  | .symbol "(" :: .symbol "-" :: .name "INT64_C" :: .symbol "(" :: .number n :: .symbol ")" ::
    .symbol "-" :: .number 1 :: .symbol ")" :: rest => do
    guard (n < 2^63)
    return (-(Int.ofNat n)-1,rest)
  | _ => none

private def compare : Reader Predicate
  | .symbol "*" :: .symbol "(" :: .name "const" :: .name "unsigned" ::
    .name "char" :: .symbol "*" :: .symbol ")" :: ts => do
    let (p,.symbol ">" :: .number 1 :: ts) ← addressOf ts | none
    return (⟨p,.flag⟩,ts)
  | .symbol "(" :: .name "__int128" :: .symbol ")" :: .symbol "(" :: ts => do
    let (p,.symbol ")" :: .symbol op :: ts) ← path ts | none
    let (n,ts) ← limit ts
    match op with
    | "<" => return (⟨p,.minimum n⟩,ts)
    | ">" => return (⟨p,.maximum n⟩,ts)
    | _ => none
  | _ => none

def predicate : Reader Predicate
  | .name "if" :: .symbol "(" :: ts => do
    let (p,.symbol ")" :: .name "valid" :: .symbol "=" :: .name "false" :: .symbol ";" :: rest) ← compare ts | none
    return (p,rest)
  | _ => none

end Parser

end Vive.C.Objects
