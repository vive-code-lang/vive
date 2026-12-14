-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Runtime.Elements
import Vive.C.Views.Runtime.Active
import Vive.C.Scalar.Header.Control

/-! Parse the active function bodies and the descriptor layouts in
    the supplied C header. Substitutions use the target's unsigned
    uintptr_t and its maximum, preserving casts in the expression AST. -/
namespace Vive.C.Views.Runtime.Parser
open Scalar (Token Expr Place)
open Scalar.Header (structLayout)

private def clean (text : String) : Option String := do
  guard (!(text.contains '"' || text.contains '\'' || text.contains '\\' || text.contains '?'))
  let first :: parts := text.splitOn "/*" | none
  let tail ← parts.mapM fun part => do
    let [_,rest] := part.splitOn "*/" | none
    return rest
  return String.intercalate " " (first::tail)

private def expand : Token → Token
  | .name "UINTPTR_MAX" => .unsigned (2^64-1)
  | .name "uintptr_t" => .name "uint64_t"
  | other => other

private def expr := Scalar.Parser.expression {intrinsics := true}

private def declarator : Read (Place × Expr) := do
  let id ← Read.named
  guard (Scalar.Lexer.identifier id)
  return (.name id,← Read.after "=" expr)

private def statement : Read (Body → Body) := do
  if let .name ty :: rest := ← get then
    if ty == "bool" || ty == "uint64_t" then
      set rest
      let decls ← Scalar.TokenReader.commaList ";" declarator
      let t := if ty == "bool" then Scalar.Header.Formal.flag else .word
      return fun b => decls.foldr (fun (p,e) => Body.bind p t e) b
  let place ← Read.object
  guard (place == endpoint "first" || place == endpoint "last")
  return Body.bind place .word (← Read.after "=" expr <* Read.skip ";")

private def grammar : Scalar.Header.Control Body :=
  ⟨expr,statement,Body.ret,Body.branch,none⟩

def read (clang : Bool) (header name params : String) : Option Body := do
  let profile := fun directive => if directive == "#ifdef __clang__" then some clang else none
  let definition ← Scalar.Header.source profile header name "bool"
  let tokens ← Scalar.Lexer.tokenize (← clean definition)
  let args := "static inline bool " ++ name ++ "(" ++ params ++ ") {"
  let tail := (← Scalar.Header.consume args tokens).map expand
  let (b,[.symbol "}"]) ← grammar.read tail | none
  return b

def library (clang : Bool) (header : String) : Option Library := do
  Elements.read header
  unless guardDefinitions header == some [hintedGuard,plainGuard] do none
  structLayout header "vv_slice" "const void *data; size_t len;"
  structLayout header "vv_bytes" "const uint8_t *data; size_t len;"
  structLayout header "vv_mutbytes" "uint8_t *data; size_t len;"
  structLayout header "vv_addr_range" "uintptr_t first,last;"
  let range := "const void *data,size_t len"
  let get := read clang header
  -- Inline the checked capacity branch, retaining both casts and the comparison operands.
  let [.name "return", .name len, .symbol "<=", .name "vv_byte_capacity", .symbol "(",
        .name data, .symbol ")", .symbol ";", .symbol "}"] ←
    Scalar.Header.functionTokens header "vv_byte_range_valid" range | none
  let base := Expr.cast .u64 (.load (.outer (.name data)))
  let room := Expr.cast .u64 (.binary .sub (.literal .int 0) base)
  let valid := Body.ret (.binary .le (.load (.outer (.name len))) room)
  let overlap ← get "vv_byte_ranges_overlap" "const void *a,size_t n,const void *b,size_t m"
  let open_ ← get "vv_addr_range_open" ("vv_addr_range *range," ++ range)
  let cached ← get "vv_addr_ranges_overlap" "vv_addr_range a,vv_addr_range b"
  return ⟨valid,overlap,open_,cached⟩

theorem read_elements (ok : library clang header = some lib) : Elements.read header = some () := by
  cases h : Elements.read header with
  | none => simp [library,h] at ok
  | some _ => rfl

theorem read_guards (ok : library clang header = some lib) :
    guardDefinitions header = some [hintedGuard,plainGuard] := by
  by_cases h : guardDefinitions header = some [hintedGuard,plainGuard]
  · exact h
  · simp [library,read_elements ok,h] at ok

end Vive.C.Views.Runtime.Parser
