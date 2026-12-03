-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Blocks
import Vive.C.Service.Body.Parser.Forwarding
import Vive.C.Service.Body.Parser.Fork

/-! Read a complete function in the closed service's C profile. The
outer declaration, labels, scalar fragments and owner accessors use
the existing C grammars. A private-bank adapter supplies the additional
rows for one activation. -/
namespace Vive.C.Service.Body.Parser
open Mapped.Body (Variable Vars)
open Scalar (Tokens Token)
open Scalar.Parser (Declarations)

private def quoted : List String → Option Tokens
  | [code] => tokenize code
  | code::raw::args => do
    let xs ← tokenize code
    let field := "\"" ++ raw ++ "\""
    guard (raw.toNat?.any (toString · == raw) || (octets field).isSome)
    return xs ++ [.symbol field] ++ (← quoted args)
  | _ => none

def lex (text : String) : Option Tokens := do
  let hint := "#if defined(__clang__) && __has_attribute(musttail)\n__attribute__((musttail))\n#endif"
  let src ← Scalar.Lexer.functionSource (text.replace hint "")
  let lines ← Service.Parser.preprocess src true
  quoted ((String.intercalate "\n" lines).splitOn "\"")

/-- Each parsed block ends with a transfer. An unlabelled block after
    that transfer has no incoming edge, but its syntax is still consumed. -/
private def labels (read : Parse Block) : Nat → Tokens → Option (List (String × Block))
  | _,[.symbol "}"] => some []
  | fuel+1,.name name :: .symbol ":" :: rest => do
    guard (Scalar.Lexer.identifier name)
    let (op,rest) ← read rest
    return (name,op) :: (← labels read fuel rest)
  | fuel+1,ts => do
    let (_,rest) ← read ts
    labels read fuel rest
  | 0,_ => none

private def worker (helpers : List Trampoline) (tokens : Tokens) : Option Function := do
  let (h,.symbol "{" :: tail) ← header tokens | none
  let (_,literals,_) := locals tail.length tail
  guard (!h.reserved)
  let tokens := .name "static" :: .name "inline" :: (← linkage tokens)
  let read := fun vs ts => forkBlock helpers vs ts <|> block vs ts
  let w ← Scalar.Parser.readFunction decls (fun vs ts => (labels (read vs) ts.length ts).map ([],·)) "" (lex := fun _ => some tokens)
  guard (w.name.startsWith "vv_p_" && decide (w.vars.map Variable.slot).Nodup)
  guard (w.vars.all (fun v => Types.supports v.ty))
  return {symbol := w.name,proc := w,signed := h.signed,banked := h.banked,literals}

private def first (level : Nat) (seen : Tokens) : Tokens → Option (Tokens × Tokens)
  | [] => none
  | tok::rest =>
    if tok == .symbol "}" && level == 1 then some ((tok::seen).reverse,rest) else
    let height := if tok == .symbol "{" then level+1 else if tok == .symbol "}" then level-1 else level
    first height (tok::seen) rest

def parse (text : String) : Option Function := do
  let ts ← lex text
  let (helpers,ts) ← trampolines ts.length ts
  let (fn,rest) ← first 0 [] ts
  let w ← worker helpers fn
  if rest.isEmpty then return w
  forwarding w rest

def unit (definitions : List String) := definitions.filterMap parse

theorem found (h : find? (unit texts) name = some f) :
    ∃ text ∈ texts, parse text = some f ∧ f.symbol = name := by
  obtain ⟨t,mem,eq⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some h)
  exact ⟨t,mem,eq,by simpa using List.find?_some h⟩

end Vive.C.Service.Body.Parser
