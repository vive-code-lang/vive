-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

private def binary (symbol : String) : Option (Nat × (Term → Term → Term)) := do
  let (prec,f) ← Scalar.Parser.infix? symbol
  let dummy := Scalar.Expr.literal .int 0
  match f dummy dummy with
  | .binary op .. => return (prec,.binary op)
  | .andAlso .. => return (prec,.logical true)
  | .orElse .. => return (prec,.logical false)
  | _ => none

private def unary : String → Option (Term → Term)
  | "*" => some .deref
  | "&" => some .address
  | "-" => some (.unary .negate)
  | "!" => some (.unary .logicalNot)
  | "~" => some (.unary .invert)
  | "++" => some (fun x => .bump x true false)
  | "--" => some (fun x => .bump x false false)
  | _ => none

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
  private def head : Nat → Read Term
    | 0,_ => none
    | n+1,.name "sizeof" :: ts => do
      if let .symbol "(" :: rest := ts then
        if let some (ty,.symbol ")" :: tail) := ctype rest then return (.size ty,tail)
      let (value,tail) ← head n ts
      return (.measure value,tail)
    | n+1,.name "VV_LITERAL" :: .symbol "(" :: ts => head n (.symbol "(" :: ts)
    | n+1,ts => do
      if let .symbol "(" :: rest := ts then
        if let some (ty,.symbol ")" :: tail) := ctype rest then
          if let (.named name,.symbol "{" :: rest) := (ty,tail) then
            let ((names,xs),rest) ← fields n rest
            return ← project n (.initializer name names xs) rest
          let (val,rest) ← head n tail
          return (.cast ty val,rest)
      if let .symbol op :: rest := ts then
        if let some make := unary op then
          let (val,rest) ← head n rest
          return (make val,rest)
      let (base,rest) ← atomic (sequence n) (arguments n) ts
      project n base rest

  private def project : Nat → Term → Read Term
    | 0,_,_ => none
    | k+1,b,.symbol "." :: .name id :: ts => project k (.field b id) ts
    | k+1,b,.symbol "->" :: .name id :: ts => project k (.field (.deref b) id) ts
    | k+1,b,.symbol "[" :: ts => do
      let (i,.symbol "]" :: ts) ← read k 1 ts | none
      project k (.index b i) ts
    | _+1,b,.symbol "++" :: ts => some (.bump b true true,ts)
    | _+1,b,.symbol "--" :: ts => some (.bump b false true,ts)
    | _+1,b,ts => some (b,ts)

  private def assignment : Nat → Read Term
    | 0,_ => none
    | n+1,ts => do
      let (lhs,ts) ← read n 1 ts
      if let .symbol "=" :: rest := ts then
        let (rhs,ts) ← assignment n rest
        return (.assign lhs rhs,ts)
      return (lhs,ts)

  private def sequence : Nat → Read Term
    | 0,_ => none
    | n+1,ts => do
      let (x,ts) ← assignment n ts
      if let .symbol "," :: tail := ts then
        let (y,ts) ← sequence n tail
        return (.then_ x y,ts)
      return (x,ts)

  private def fields : Nat → Read (List (Option String) × Arguments)
    | 0,_ => none
    | _+1,.symbol "}" :: ts => some (([],.nil),ts)
    | n+1,ts => do
      let (id,ts) := match ts with
        | .symbol "." :: .name field :: .symbol "=" :: rest => (some field,rest)
        | _ => (none,ts)
      let (value,.symbol sep :: ts) ← read n 1 ts | none
      if sep == "}" then return (([id],.cons value .nil),ts)
      guard (sep == ",")
      let ((ids,xs),rest) ← fields n ts
      return ((id::ids,.cons value xs),rest)

  private def arguments : Nat → String → Read Arguments
    | 0,_,_ => none
    | n+1,stop,ts => do
      if let .symbol s :: tail := ts then
        if s == stop then return (.nil,tail)
      let (x,.symbol sep :: tail) ← read n 1 ts | none
      if sep == stop then return (.cons x .nil,tail)
      guard (sep == ",")
      let (xs,rest) ← arguments n stop tail
      guard (stop == "}" || xs != .nil)
      return (.cons x xs,rest)

  private def read : Nat → Nat → Read Term
    | 0,_,_ => none
    | k+1,n,ts => do
      let (x,ts) ← head k ts
      suffix k n x ts

  private def suffix : Nat → Nat → Term → Read Term
    | 0,_,_,_ => none
    | k+1,n,x,ts => do
      let .symbol sep :: tail := ts | return (x,ts)
      if sep == "?" && n ≤ 1 then
        let (yes,.symbol ":" :: rest) ← read k 1 tail | none
        let (no,rest) ← read k 1 rest
        return (.conditional x yes no,rest)
      let some (prec,f) := binary sep | return (x,ts)
      if prec < n then return (x,ts)
      let (y,rest) ← read k (prec+1) tail
      suffix k n (f x y) rest
end

def expression (ts : Tokens) : Option (Term × Tokens) := read (4*ts.length+2) 1 ts

end Vive.C.Storage.Parser
