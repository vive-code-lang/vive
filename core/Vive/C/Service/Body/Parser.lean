-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Blocks

/-! Read a complete function in the closed service's C profile. The
outer declaration, labels, scalar fragments and owner accessors use
the existing C grammars. A private-bank adapter supplies the additional
rows for one activation. -/
namespace Vive.C.Service.Body.Parser
open Mapped.Body (Variable Vars)
open Scalar (Tokens Token)
open Scalar.Parser (Declarations)

private def quoted : List String → Option Tokens
  | [code] => Scalar.Lexer.tokenize code
  | code::decimal::args => do
    let xs ← Scalar.Lexer.tokenize code
    let n ← decimal.toNat?
    guard (toString n == decimal)
    return xs ++ [.symbol ("\"" ++ decimal ++ "\"")] ++ (← quoted args)
  | _ => none

def lex (text : String) : Option Tokens := do
  let src ← Scalar.Lexer.functionSource text
  let lines ← Service.Parser.preprocess src true
  quoted ((String.intercalate "\n" lines).splitOn "\"")

structure Head where
  name : String
  params : Vars
  signed : Bool
  banked : Bool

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
    let (bank,ts) ← banked ts
    let (_,params,ts) ← (Mapped.Body.Parser.declarations {}).signature (.name "bool" :: .name name :: .symbol "(" :: ts)
    return (⟨name,params,ret_ == "int",bank⟩,ts)
  | _ => none

def header : Parse Head
  | .name "static" :: .name "inline" :: ts => signature ts
  | _ => none

def decls : Declarations Variable :=
  { Mapped.Body.Parser.declarations {} with
    signature := fun ts => do
      let (h,tail) ← signature ts
      return (h.name,h.params,tail) }

private def worker (tokens : Tokens) : Option Function := do
  let (h,_) ← header tokens
  let w ← Scalar.Parser.parseWorkerIn decls block "" (lex := fun _ => some tokens)
  guard (w.name.startsWith "vv_p_" && decide (w.vars.map Variable.slot).Nodup)
  guard (w.vars.all (fun v => v.ty == .word || v.ty == .owner))
  return {symbol := w.name,proc := w,signed := h.signed,banked := h.banked}

private def first (level : Nat) (seen : Tokens) : Tokens → Option (Tokens × Tokens)
  | [] => none
  | tok::rest =>
    if tok == .symbol "}" && level == 1 then some ((tok::seen).reverse,rest) else
    let height := if tok == .symbol "{" then level+1 else if tok == .symbol "}" then level-1 else level
    first height (tok::seen) rest

private def forwarding (w : Function) (ts : Tokens) : Option Function := do
  let (h,.symbol "{" :: ts) ← header ts | none
  guard (h.banked && w.banked && h.signed == w.signed && h.params == w.proc.params && h.name ++ "_body" == w.symbol)
  let .name "struct" :: .name "vive_row" :: .name "locals" :: .symbol "[" :: .number n :: _ := ts | none
  guard (n > 0)
  let public_ := (List.range h.params.length).map fun i => s!"banks[{i}]"
  let private_ := (List.range n).map fun i => s!"&locals[{i}]"
  let frame := String.intercalate ", " (public_++private_)
  let args := String.intercalate ", " ("frame" :: h.params.map Variable.name)
  let target := s!"{w.symbol}({args})"
  let required := s!"struct vive_row locals[{n}]" ++ " = {0};" ++ s!"vive_init_private(locals, {n});" ++
    "struct vive_row *frame[] = {" ++ frame ++ "};" ++ s!"int status = {target};vive_dispose(locals, {n});" ++ "return status;}"
  guard (ts == (← Scalar.Lexer.tokenize required))
  return {w with symbol := h.name,privateRows := n}

def parse (text : String) : Option Function := do
  let ts ← lex text
  let (fn,rest) ← first 0 [] ts
  let w ← worker fn
  if rest.isEmpty then return w
  forwarding w rest

def unit (definitions : List String) := definitions.filterMap parse

theorem found (h : find? (unit texts) name = some f) :
    ∃ text ∈ texts, parse text = some f ∧ f.symbol = name := by
  obtain ⟨t,mem,eq⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some h)
  exact ⟨t,mem,eq,by simpa using List.find?_some h⟩

end Vive.C.Service.Body.Parser
