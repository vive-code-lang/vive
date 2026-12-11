-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Fuel
import Vive.C.Storage.Parser.Types
import Vive.C.Storage.Syntax
import Vive.C.Scalar.Expressions

/-! Expressions with address taking, member selection and indexing.
The precedence table and scalar literal syntax come from the existing
integer C grammar. Index updates retain their pre/post timing. -/
namespace Vive.C.Storage.Parser
open Scalar (Tokens)

private def literal : Read Term := fun ts => do
  let (.literal ty n,tail) ← Scalar.Parser.primary {} ts | none
  guard (n ≤ ty.upper)
  return (.literal ⟨ty,n⟩,tail)

private abbrev binary := Scalar.Parser.infixOperator? Term.binary (Term.logical true) (Term.logical false)

private def unary : String → Option (Term → Term)
  | "*" => some .deref
  | "&" => some .address
  | "++" => some (fun x => .bump x true false)
  | "--" => some (fun x => .bump x false false)
  | symbol => (Scalar.Parser.unary? symbol).map Term.unary

private def path : Read (List String)
  | .name id :: .symbol "." :: ts => do
    let (rest,ts) ← path ts
    return (id::rest,ts)
  | .name id :: ts => some ([id],ts)
  | _ => none

private def atomic (read : Read Term) (args : String → Read Arguments) : Read Term := fun ts => do
  if let some x := literal ts then return x
  match ts with
  | .name "NULL" :: rest => return (.null,rest)
  | .name "offsetof" :: .symbol "(" :: rest =>
    let (ty,.symbol "," :: ts) ← ctype rest | none
    let (names,.symbol ")" :: rest) ← path ts | none
    return (.offset ty names,rest)
  | .symbol "(" :: .name name :: .symbol ")" :: .symbol "(" :: ts =>
    guard (["memcpy","memmove","memset"].contains name)
    let (xs,rest) ← args ")" ts
    return (.invoke name xs,rest)
  | .name name :: .symbol "(" :: ts =>
    guard (name.startsWith "vv_" || Scalar.Lexer.identifier name)
    let (xs,rest) ← args ")" ts
    return (.invoke name xs,rest)
  | .name name :: ts => do
    guard (Scalar.Lexer.identifier name)
    return (.name name,ts)
  | .symbol "(" :: rest =>
    let (x,.symbol ")" :: rest) ← read rest | none
    return (x,rest)
  | _ => none

mutual
  private def head : Fuel → Read Term
    | .done,_ => none
    | .more next,.name "sizeof" :: ts => do
      if let .symbol "(" :: rest := ts then
        if let some (ty,.symbol ")" :: tail) := ctype rest then return (.size ty,tail)
      let (value,tail) ← head (next ()) ts
      return (.measure value,tail)
    | .more next,.name "VV_LITERAL" :: .symbol "(" :: ts => head (next ()) (.symbol "(" :: ts)
    | .more next,ts => do
      if let .symbol "(" :: rest := ts then
        if let some (ty,.symbol ")" :: tail) := ctype rest then
          if let (.named name,.symbol "{" :: rest) := (ty,tail) then
            let ((names,xs),rest) ← fields (next ()) rest
            return ← project (next ()) (.initializer name names xs) rest
          let (val,rest) ← head (next ()) tail
          return (.cast ty val,rest)
      if let .symbol op :: rest := ts then
        if let some make := unary op then
          let (val,rest) ← head (next ()) rest
          return (make val,rest)
      let (base,rest) ← atomic (sequence (next ())) (arguments (next ())) ts
      project (next ()) base rest

  private def project : Fuel → Term → Read Term
    | .done,_,_ => none
    | .more next,b,.symbol "." :: .name id :: ts => project (next ()) (.field b id) ts
    | .more next,b,.symbol "->" :: .name id :: ts => project (next ()) (.field (.deref b) id) ts
    | .more next,b,.symbol "[" :: ts => do
      let (i,.symbol "]" :: ts) ← read (next ()) 1 ts | none
      project (next ()) (.index b i) ts
    | .more _,b,.symbol "++" :: ts => some (.bump b true true,ts)
    | .more _,b,.symbol "--" :: ts => some (.bump b false true,ts)
    | .more _,b,ts => some (b,ts)

  private def assignment : Fuel → Read Term
    | .done,_ => none
    | .more next,ts => do
      let (lhs,ts) ← read (next ()) 1 ts
      if let .symbol "=" :: rest := ts then
        let (rhs,ts) ← assignment (next ()) rest
        return (.assign lhs rhs,ts)
      return (lhs,ts)

  private def sequence : Fuel → Read Term
    | .done,_ => none
    | .more next,ts => do
      let (x,ts) ← assignment (next ()) ts
      if let .symbol "," :: tail := ts then
        let (y,ts) ← sequence (next ()) tail
        return (.then_ x y,ts)
      return (x,ts)

  private def fields : Fuel → Read (List (Option String) × Arguments)
    | .done,_ => none
    | .more _,.symbol "}" :: ts => some (([],.nil),ts)
    | .more next,ts => do
      let (id,ts) := match ts with
        | .symbol "." :: .name field :: .symbol "=" :: rest => (some field,rest)
        | _ => (none,ts)
      let (value,.symbol sep :: ts) ← read (next ()) 1 ts | none
      if sep == "}" then return (([id],.cons value .nil),ts)
      guard (sep == ",")
      let ((ids,xs),rest) ← fields (next ()) ts
      return ((id::ids,.cons value xs),rest)

  private def arguments : Fuel → String → Read Arguments
    | .done,_,_ => none
    | .more next,stop,ts => do
      if let .symbol s :: tail := ts then
        if s == stop then return (.nil,tail)
      let (x,.symbol sep :: tail) ← read (next ()) 1 ts | none
      if sep == stop then return (.cons x .nil,tail)
      guard (sep == ",")
      let (xs,rest) ← arguments (next ()) stop tail
      guard (stop == "}" || xs != .nil)
      return (.cons x xs,rest)

  private def read : Fuel → Nat → Read Term
    | .done,_,_ => none
    | .more next,n,ts => do
      let (x,ts) ← head (next ()) ts
      suffix (next ()) n x ts

  private def suffix : Fuel → Nat → Term → Read Term
    | .done,_,_,_ => none
    | .more next,n,x,ts => do
      let .symbol sep :: tail := ts | return (x,ts)
      if sep == "?" && n ≤ 1 then
        let (yes,.symbol ":" :: rest) ← read (next ()) 1 tail | none
        let (no,rest) ← read (next ()) 1 rest
        return (.conditional x yes no,rest)
      let some (prec,f) := binary sep | return (x,ts)
      if prec < n then return (x,ts)
      let (y,rest) ← read (next ()) (prec+1) tail
      suffix (next ()) n (f x y) rest
end

def expression (ts : Tokens) : Option (Term × Tokens) := read (.tokens 4 2 ts) 1 ts

end Vive.C.Storage.Parser
