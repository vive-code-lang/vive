-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Storage.Parser.Filling
import Vive.C.Storage.Parser.Block
import Vive.C.Reader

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

@[inline] private def punct (s : String) : Read Unit
  | .symbol key :: rest => if key == s then some ((),rest) else none
  | _ => none

private def declarators (ty : Ty) (ro : Bool) : Fuel → Read (Statement α)
  | .done => failure
  | .more next => do
    let .name id :: ts ← get | failure
    set ts
    guard (Scalar.Lexer.identifier id)
    let value ← if (← optional (punct "=")).isSome then some <$> expression else pure none
    let decl := Statement.declare ⟨id,ty,value,ro,none⟩
    if (← optional (punct ";")).isSome then return decl
    match ty with
    | .named _ => punct ","
    | .ptr .. => Read.skip ", *"
    | _ => failure
    return .seq decl (← declarators ty ro (next ()))

private def declaration : Read (Statement α) := fun ts => do
  if let some (scope,rest) := Scalar.Parser.staticTable ts then
    if let [(name,table)] := scope.tables then
      guard (some table.ty == Scalar.CType.parse? "uint8_t")
      let data := table.elements.map (fun n => n.toNat.toUInt8)
      return (.declare ⟨name,.ptr .u8 true,none,true,some data⟩,rest)
  let (t,tail) ← ctype ts
  let ro := ts.head? == some (.name "const") && (t matches .named _)
  declarators t ro (.length tail) tail

private def simple : Read (Statement α)
  | .symbol ";" :: rest => some (.nil,rest)
  | .name "return" :: .symbol ";" :: rest => some (.finish (.result 0),rest)
  | .name "return" :: ts@(.name "vv_buffer_zeroed" :: _) => do
    let (call@(.invoke "vv_buffer_zeroed" _),.symbol ";" :: rest) ← expression ts | none
    return (.choose call (.finish (.result 1)) (.finish (.result 0)),rest)
  | .name "break" :: .symbol ";" :: rest => some (.leave false,rest)
  | .name "continue" :: .symbol ";" :: rest => some (.leave true,rest)
  | ts => do
    if let some (target,ts) := Scalar.Parser.jump ts then return (.finish (.label target),ts)
    if let some (code,ts) := returned ts then return (.finish (.result code),ts)
    -- A type name precedes another name or a pointer declarator.
    if ts matches .name _ :: .name _ :: _ | .name _ :: .symbol "*" :: _ then
      if let some row := declaration ts then return row
    let (a,tail) ← action ts
    return (.act a,tail)

private def advance : Read (Statement α) := do
  if (← optional (punct ")")).isSome then return .nil
  return .act (← expressionAction ")")

@[inline] private def test : Read Term := expression <* punct ")"

mutual
  private def statement (native : Read α) : Nat → Read (Statement α)
    | 0 => failure
    | k+1 => do
      match ← get with
      | .symbol "{" :: ts =>
        set ts
        return .scope (← statements native k)
      | .name "if" :: .symbol "(" :: ts =>
        set ts
        let cond_ ← test
        let yes ← statement native k
        let no ← if ← Read.accept "else" then statement native k else pure .nil
        return .choose cond_ yes no
      | .name "switch" :: .symbol "(" :: ts =>
        set ts
        let selector ← test
        let body ← Read.after "{ case 0 :" (statements native k)
        return .choose (.binary .eq selector (.literal ⟨.int,0⟩)) body .nil
      | .name "while" :: .symbol "(" :: ts =>
        set ts
        return .repeat_ (some (← test)) true (← statement native k) .nil
      | .name "do" :: ts =>
        set ts
        let body ← statement native k
        let cond_ ← Read.after "while (" test
        punct ";"
        return .repeat_ (some cond_) false body .nil
      | .name "for" :: .symbol "(" :: ts =>
        set ts
        let first ← simple
        let cond_ ← if (← get).head? == some (.symbol ";") then pure none else some <$> expression
        punct ";"
        let last ← advance
        return .scope (.seq first (.repeat_ cond_ true (← statement native k) last))
      | _ => simple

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
        | none => filling ts <|> statement native k ts
      let (tail,rest) ← statements native k ts
      return (.seq op tail,rest)
end

def control (native : Read α) (ts : Tokens) : Option (Statement α) :=
  Read.complete (statements native (2*ts.length+1)) ts

end Vive.C.Storage.Parser
