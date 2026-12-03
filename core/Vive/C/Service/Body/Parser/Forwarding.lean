-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Templates
import Vive.C.Scalar.Worker

/-!
Recognize the actual stack-local row initializer, pointer vector,
call into the worker body and disposal. The reserved variant additionally
has a normal entry that allocates one range and forwards its base.
-/
namespace Vive.C.Service.Body.Parser

open Mapped.Body (Variable Vars)
open Scalar (Tokens Token)

open Scalar.Parser (Declarations)

structure Head where
  name : String
  params : Vars
  signed : Bool
  banked : Bool
  reserved : Bool

private def banked : Tokens → Option (Bool × Tokens)
  | .name "struct" :: .name "vive_row" :: .symbol "*" :: .name "const" :: .symbol "*" :: .name "banks" :: tail =>
    match tail with
    | .symbol "," :: rest => some (true,rest)
    | .symbol ")" :: _ => some (true,.name "void" :: tail)
    | _ => none
  | ts => some (false,ts)

def signature : Parse Head
  | .name ret_ :: .name name :: .symbol "(" :: ts => do
    guard (ret_ == "int" || ret_ == "bool")
    let (reserved,ts) := optionalText "uint64_t first," ts
    let (bank,ts) ← banked ts
    let (_,params,ts) ← (Mapped.Body.Parser.declarations {}).signature (.name "bool" :: .name name :: .symbol "(" :: ts)
    return (⟨name,params,ret_ == "int",bank,reserved⟩,ts)
  | _ => none

def header : Parse Head := fun ts => (linkage ts).bind signature

def decls : Declarations Variable :=
  { Mapped.Body.Parser.declarations {} with
    signature := fun ts => do
      let (h,tail) ← signature ts
      return (h.name,h.params,tail) }


private def matchesHeader (w : Function) (h : Head) : Bool :=
  h.banked && w.banked && h.signed == w.signed && h.params == w.proc.params

def forwarding (w : Function) (ts : Tokens) : Option Function := do
  let (h,.symbol "{" :: ts) ← header ts | none
  let symbol ← if h.reserved then reservedName? h.name else some h.name
  guard (matchesHeader w h && symbol ++ "_body" == w.symbol)
  let .name "struct" :: .name "vive_row" :: .name "locals" :: .symbol "[" :: .number n :: _ := ts | none
  guard (n > 0)
  let public_ := (List.range h.params.length).map fun i => s!"banks[{i}]"
  let private_ := (List.range n).map fun i => s!"&locals[{i}]"
  let frame := String.intercalate ", " (public_++private_)
  let args := String.intercalate ", " ("frame" :: h.params.map Variable.name)
  let init := if h.reserved then s!"vive_init_private_at(locals, {n}, first);" else s!"vive_init_private(locals, {n});"
  let required := s!"struct vive_row locals[{n}]" ++ " = {0};" ++ init ++
    "struct vive_row *frame[] = {" ++ frame ++ "};" ++ s!"int status = {w.symbol}({args});vive_dispose(locals, {n});" ++ "return status;}"
  let rest ← consume required ts
  if h.reserved then
    let (entry,tail) ← header rest
    guard (!entry.reserved && entry.name == symbol && matchesHeader w entry)
    let actuals := String.intercalate ", " (s!"vive_reserve_private({n})" :: "banks" :: entry.params.map Variable.name)
    guard (tail == (← Scalar.Lexer.tokenize ("{return " ++ h.name ++ "(" ++ actuals ++ ");}")))
  else
    guard rest.isEmpty
  return {w with symbol,privateRows := n,reserved := h.reserved}

end Vive.C.Service.Body.Parser
