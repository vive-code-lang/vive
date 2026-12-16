-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Bytes
import Vive.C.Scalar.Function

/-!
Recognize the actual stack-local row initializer, pointer vector,
call into the worker body and disposal. The reserved variant additionally
has a normal entry that allocates one range and forwards its base.
-/
namespace Vive.C.Service.Body.Parser

open Mapped.Body (Variable Vars)
open Scalar (Tokens Token)

structure Head where
  name : String
  params : Vars
  signed : Bool
  banked : Bool
  reserved : Bool

def banked : Tokens → Option (Bool × Tokens)
  | .name "struct" :: .name "vive_row" :: .symbol "*" :: .name "const" :: .symbol "*" :: .name "banks" :: tail =>
    match tail with
    | .symbol "," :: rest => some (true,rest)
    | .symbol ")" :: _ => some (true,.name "void" :: tail)
    | _ => none
  | ts => some (false,ts)

def signature : Parse Head := do
  let ret_ ← Read.named
  guard (ret_ == "int" || ret_ == "bool")
  let name ← Read.named
  guard (Scalar.Lexer.identifier name)
  Read.skip "("
  let reserved ← Read.accept "uint64_t first,"
  let bank ← banked
  let params ← Scalar.TokenReader.formals (Types.variable true)
  let params := params.zipIdx.map fun (v,i) => {v with slot := i}
  return ⟨name,params,ret_ == "int",bank,reserved⟩

def header : Parse Head := fun ts => (linkage ts).bind signature

private def localVariable : Parse (Variable × Option (Array UInt8)) := fun ts => do
  let (v,ts) ← Types.variable false ts
  let slot ← if v.name.startsWith "place" then (v.name.drop 5).toNat? else Mapped.Body.Parser.localSlot v.name
  let v := {v with slot}
  if let .symbol ";" :: rest := ts then return ((v,none),rest)
  guard (v.ty == .text)
  let (data,rest) ← byteInitializer ts
  return ((v,some data),rest)

/-- Number scratch places after ordinary slots before attaching each initializer. -/
def locals (arity : Nat) (ts : Tokens) : Vars × List (Nat × Array UInt8) × Tokens :=
  let (items,ts) := Scalar.TokenReader.many localVariable ts
  let first := items.foldl (fun i (v,_) => max i v.slot) arity + 1
  let (vars,literals) := items.foldr (fun (v,init) (vs,ls) =>
    let v := if v.name.startsWith "place" then {v with slot := first+v.slot} else v
    (v::vs,init.elim ls fun xs => (v.slot,xs)::ls)) ([],[])
  (vars,literals,ts)

private def matchesHeader (w : Function) (h : Head) : Bool :=
  h.banked == w.banked && h.signed == w.signed && h.params == w.proc.params

def forwarding (w : Function) (ts : Tokens) : Option Function := do
  let (h,.symbol "{" :: ts) ← header ts | none
  let symbol ← if h.reserved then reservedName? h.name else some h.name
  guard (matchesHeader w h && symbol ++ "_body" == w.symbol)
  if let .name "vv_rt_reserve_private" :: .symbol "(" :: .number n :: _ := ts then
    let params := h.params.map Variable.name
    let args := String.intercalate ", " (if w.banked then "banks" :: params else params)
    guard (!h.reserved && n > 0 &&
      ts == (← Scalar.Lexer.tokenize (s!"vv_rt_reserve_private({n});return {w.symbol}({args});" ++ "}")))
    return {w with symbol,privateCount := n,privateRows := 0}
  guard w.banked
  let .name "struct" :: .name "vive_row" :: .name "locals" :: .symbol "[" :: .number n :: _ := ts | none
  guard (n > 0)
  let public_ := (List.range h.params.length).map fun i => s!"banks[{i}]"
  let private_ := (List.range n).map fun i => s!"&locals[{i}]"
  let frame := String.intercalate ", " (public_++private_)
  let args := String.intercalate ", " ("frame" :: h.params.map Variable.name)
  let init := if h.reserved then s!"vv_rt_init_private_at(locals, {n}, first);" else s!"vv_rt_init_private(locals, {n});"
  let ts ← consume (s!"struct vive_row locals[{n}]" ++ " = {0};" ++ init ++
    "struct vive_row *frame[] = {" ++ frame ++ "};" ++ s!"int status = {w.symbol}({args});") ts
  let dispose := w.catalog.observed || ts.head? == some (.name "vv_rt_dispose")
  let rest ← consume ((if dispose then s!"vv_rt_dispose(locals, {n});" else "") ++ "return status;}") ts
  if h.reserved then
    let (entry,tail) ← header rest
    guard (!entry.reserved && entry.name == symbol && matchesHeader w entry)
    let actuals := String.intercalate ", " (s!"vv_rt_reserve_private({n})" :: "banks" :: entry.params.map Variable.name)
    guard (tail == (← Scalar.Lexer.tokenize ("{return " ++ h.name ++ "(" ++ actuals ++ ");}")))
  else
    guard rest.isEmpty
  return {w with symbol,privateCount := n,privateRows := n,reserved := h.reserved}

end Vive.C.Service.Body.Parser
