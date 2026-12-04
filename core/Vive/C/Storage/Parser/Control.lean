-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Storage.Control
import Vive.C.Storage.Parser.Block

/-!
# Scoped statements of a C worker

In a list of statements the caller may recognize a sequence ending
in a known transfer. A single conditional or loop body consumes only
its own statement. A compound contains an ordered list of declarations
and statements. A for initializer has its own enclosing scope.
-/
namespace Vive.C.Storage.Parser
open Scalar (Tokens)
open Control (Statement)

private def declarators (ty : Ty) (ro : Bool) : Nat → Read (Statement α)
  | k+1,.name id :: ts => do
    guard (Scalar.Lexer.identifier id)
    let (value,ts) ← match ts with
      | .symbol "=" :: rest => do
        let (v,rest) ← expression rest
        some (some v,rest)
      | ts => some (none,ts)
    let decl := Statement.declare ⟨id,ty,value,ro,none⟩
    match ts with
    | .symbol ";" :: rest => return (decl,rest)
    | .symbol "," :: rest =>
      let rest ← match ty,rest with
        | .named _,rs => some rs
        | .ptr ..,.symbol "*" :: rs => some rs
        | _,_ => none
      let (tail,rest) ← declarators ty ro k rest
      return (.seq decl tail,rest)
    | _ => none
  | _,_ => none

private def declaration : Read (Statement α) := fun ts => do
  if let some (scope,rest) := Scalar.Parser.staticTable ts then
    if let [(name,table)] := scope.tables then
      guard (some table.ty == Scalar.CType.parse? "uint8_t")
      let data := table.elements.map (fun n => n.toNat.toUInt8)
      return (.declare ⟨name,.ptr .u8 true,none,true,some data⟩,rest)
  let (t,tail) ← ctype ts
  let ro := ts.head? == some (.name "const") && (t matches .named _)
  declarators t ro tail.length tail

private def simple : Read (Statement α)
  | .symbol ";" :: rest => some (.nil,rest)
  | .name "return" :: .symbol ";" :: rest => some (.finish (.result 0),rest)
  | .name "break" :: .symbol ";" :: rest => some (.leave false,rest)
  | .name "continue" :: .symbol ";" :: rest => some (.leave true,rest)
  | ts => do
    if let some (target,ts) := Scalar.Parser.jump ts then return (.finish (.label target),ts)
    if let some (code,ts) := returned ts then return (.finish (.result code),ts)
    if let some row := declaration ts then return row
    let (a,tail) ← action ts
    return (.act a,tail)

private def advance : Read (Statement α)
  | .symbol ")" :: tail => some (.nil,tail)
  | ts => do
    let (lhs,ts) ← expression ts
    if let .symbol ")" :: tail := ts then return (.act (.discard lhs),tail)
    let .symbol op :: tail := ts | none
    let (rhs,.symbol ")" :: rest) ← expression tail | none
    let update ← match op with
      | "=" => some (Action.assign lhs rhs)
      | "+=" => some (Action.modify .add lhs rhs)
      | "-=" => some (Action.modify .sub lhs rhs)
      | _ => none
    return (.act update,rest)

private def condition : Read (Option Term)
  | .symbol ";" :: tail => some (none,tail)
  | ts => do
    let (term,.symbol ";" :: rest) ← expression ts | none
    return (some term,rest)

mutual
  private def statement (native : Read α) : Nat → Read (Statement α)
    | 0,_ => none
    | k+1,.symbol "{" :: rest => do
      let (body,tail) ← statements native k rest
      return (.scope body,tail)
    | k+1,.name "if" :: .symbol "(" :: ts => do
      let (c,.symbol ")" :: ts) ← expression ts | none
      let (yes,ts) ← statement native k ts
      if let .name "else" :: ts := ts then
        let (no,tail) ← statement native k ts
        return (.choose c yes no,tail)
      return (.choose c yes .nil,ts)
    | k+1,.name "switch" :: .symbol "(" :: ts => do
      let (selector,.symbol ")" :: .symbol "{" :: .name "case" :: .number 0 :: .symbol ":" :: ts) ← expression ts | none
      let (body,rest) ← statements native k ts
      return (.choose (.binary .eq selector (.literal ⟨.int,0⟩)) body .nil,rest)
    | k+1,.name "while" :: .symbol "(" :: ts => do
      let (c,.symbol ")" :: ts) ← expression ts | none
      let (body,rest) ← statement native k ts
      return (.repeat_ (some c) true body .nil,rest)
    | k+1,.name "do" :: ts => do
      let (body,.name "while" :: .symbol "(" :: ts) ← statement native k ts | none
      let (c,.symbol ")" :: .symbol ";" :: ts) ← expression ts | none
      return (.repeat_ (some c) false body .nil,ts)
    | k+1,.name "for" :: .symbol "(" :: ts => do
      let (first,ts) ← simple ts
      let (test,ts) ← condition ts
      let (last,ts) ← advance ts
      let (body,tail) ← statement native k ts
      return (.scope (.seq first (.repeat_ test true body last)),tail)
    | _,ts => simple ts

  private def statements (native : Read α) : Nat → Read (Statement α)
    | _,.symbol "}" :: rest => some (.nil,rest)
    | 0,_ => none
    | k+1,.name id :: .symbol ":" :: ts => do
      guard (Scalar.Lexer.identifier id)
      let (tail,rest) ← statements native k ts
      return (.seq (.mark id) tail,rest)
    | k+1,ts => do
      let (op,ts) ← match native ts with
        | some (operation,rest) => some (Statement.native operation,rest)
        | none => statement native k ts
      let (tail,rest) ← statements native k ts
      return (.seq op tail,rest)
end

def control (native : Read α) (ts : Tokens) : Option (Statement α) := do
  let (body,[]) ← statements native (2*ts.length+1) ts | none
  return body

end Vive.C.Storage.Parser
