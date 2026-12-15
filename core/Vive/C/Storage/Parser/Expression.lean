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
  let (.literal ty n,tail) ← Scalar.Parser.primaryWith (fun _ _ => none) ts | none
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

private abbrev Entries := List (Option String) × Arguments

private def atomic (read : Read Term) (args : Read Entries) : Read Term := fun ts => do
  if let some x := literal ts then return x
  match ts with
  | .name name :: rest =>
    if name == "NULL" then return (.null,rest)
    if let .symbol "(" :: ts := rest then
      if name == "VV_ZERO" then
        let (.named name,.symbol ")" :: rest) ← ctype ts | none
        return (.initializer name [] .nil,rest)
      if name == "offsetof" then
        let (ty,.symbol "," :: ts) ← ctype ts | none
        let (names,.symbol ")" :: rest) ← path ts | none
        return (.offset ty names,rest)
      guard (name.startsWith "vv_" || Scalar.Lexer.identifier name)
      return ← invoke name ts
    guard (Scalar.Lexer.identifier name)
    return (.name name,rest)
  | .symbol "(" :: rest =>
    if let .name name :: .symbol ")" :: .symbol "(" :: ts := rest then
      guard (["memcpy","memmove","memset"].contains name)
      return ← invoke name ts
    let (x,.symbol ")" :: rest) ← read rest | none
    return (x,rest)
  | _ => none
where
  invoke (name : String) : Read Term := fun ts => do
    let ((_,xs),rest) ← args ts
    return (.invoke name xs,rest)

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
            let ((names,xs),rest) ← entries (next ()) true [] [] rest
            return ← project (next ()) (.initializer name names xs) rest
          let (val,rest) ← head (next ()) tail
          return (.cast ty val,rest)
      if let .symbol op :: rest := ts then
        if let some make := unary op then
          let (val,rest) ← head (next ()) rest
          return (make val,rest)
      let (base,rest) ← atomic (sequence (next ())) (entries (next ()) false [] []) ts
      project (next ()) base rest

  private def project : Fuel → Term → Read Term
    | .done,_,_ => none
    | .more next,b,ts => do
      let .symbol op :: tail := ts | return (b,ts)
      if op == "." || op == "->" then
        let .name id :: rest := tail | return (b,ts)
        let base := if op == "." then b else .deref b
        return ← project (next ()) (.field base id) rest
      if op == "[" then
        let (i,.symbol "]" :: rest) ← read (next ()) 1 tail | none
        return ← project (next ()) (.index b i) rest
      if op == "++" || op == "--" then return (.bump b (op == "++") true,tail)
      return (b,ts)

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

  /-- Both lists may be empty. Only initializers allow a trailing comma. -/
  private def entries : Fuel → Bool → List (Option String) → List Term → Read Entries
    | .done,_,_,_,_ => none
    | .more next,fields,names,rev,ts =>
      let close := if fields then "}" else ")"
      let finish := fun (ids : List (Option String)) (xs : List Term) =>
        (ids.reverse, xs.foldl (fun tail x => Arguments.cons x tail) .nil)
      let closed := match ts with
        | .symbol sep :: _ => sep == close
        | _ => false
      if closed then
        if fields || rev.isEmpty then some (finish names rev,ts.tail) else none
      else
        let (names,ts) := match fields,ts with
          | true,.symbol "." :: .name id :: .symbol "=" :: rest => (some id :: names,rest)
          | true,_ => (none :: names,ts)
          | false,_ => (names,ts)
        let fuel := next ()
        match read fuel 1 ts with
        | some (x,.symbol sep :: rest) =>
          match Scalar.TokenReader.endsList close sep with
          | some true => some (finish names (x::rev),rest)
          | some false => entries fuel fields names (x::rev) rest
          | none => none
        | _ => none

  private def read : Fuel → Nat → Read Term
    | .done,_,_ => none
    | .more next,n,ts => do
      let (x,ts) ← head (next ()) ts
      suffix (next ()) n x ts

  private def suffix : Fuel → Nat → Term → Read Term
    | .done,_,_,_ => none
    | .more next,n,x,ts =>
      Scalar.Parser.suffixWith binary Term.conditional (fun p rest => read (next ()) p rest)
        (fun y rest => suffix (next ()) n y rest) n x ts
end

def expression (ts : Tokens) : Option (Term × Tokens) := read (.tokens 4 2 ts) 1 ts

end Vive.C.Storage.Parser
