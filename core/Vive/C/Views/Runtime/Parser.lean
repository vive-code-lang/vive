-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Runtime.Elements
import Vive.C.Views.Runtime.Active

/-! Parse the active function bodies and the descriptor layouts in
    the supplied C header. Substitutions use the target's unsigned
    uintptr_t and its maximum, preserving casts in the expression AST. -/
namespace Vive.C.Views.Runtime.Parser
open Scalar (Tokens Token Expr Place)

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

private def declarators : Nat → Tokens → Option (List (Place × Expr) × Tokens)
  | k+1,.name var :: .symbol "=" :: tail => do
    guard (Scalar.Lexer.identifier var)
    let (value,ts) ← expr tail
    let d := (Place.name var,value)
    match ts with
    | .symbol ";" :: rest => return ([d],rest)
    | .symbol "," :: rest =>
      let (ds,rest) ← declarators k rest
      return (d::ds,rest)
    | _ => none
  | _,_ => none

private def body : Nat → Tokens → Option (Body × Tokens)
  | _+1,.name "return" :: ts => do
    let (x,.symbol ";" :: rest) ← expr ts | none
    return (.ret x,rest)
  | k+1,.name "if" :: .symbol "(" :: ts => do
    let (test,.symbol ")" :: tail) ← expr ts | none
    let (yes,rest) ← match tail with
      | .symbol "{" :: tail => do
        let (b,.symbol "}" :: rest) ← body k tail | none
        pure (b,rest)
      | .name "return" :: _ => body k tail
      | _ => none
    let (no,rest) ← body k rest
    return (.branch test yes no,rest)
  | k+1,ts => do
    if let .name ty :: tail := ts then
      if ty == "bool" || ty == "uint64_t" then
        let (decls,rest) ← declarators k tail
        let (b,rest) ← body k rest
        let t := if ty == "bool" then Scalar.Header.Formal.flag else .word
        return (decls.foldr (fun (p,e) b => Body.bind p t e b) b,rest)
    let (.outer p,.symbol "=" :: tail) ← Scalar.Parser.object {} ts | none
    guard (p == endpoint "first" || p == endpoint "last")
    let (v,.symbol ";" :: tail) ← expr tail | none
    let (b,rest) ← body k tail
    return (.bind p .word v b,rest)
  | 0,_ => none

def read (clang : Bool) (header name params : String) : Option Body := do
  let profile := fun directive => if directive == "#ifdef __clang__" then some clang else none
  let definition ← Scalar.Header.source profile header name "bool"
  let tokens ← Scalar.Lexer.tokenize (← clean definition)
  let args ← Scalar.Lexer.tokenize ("static inline bool " ++ name ++ "(" ++ params ++ ") {")
  guard (tokens.take args.length == args)
  let tail := (tokens.drop args.length).map expand
  let (b,[.symbol "}"]) ← body tail.length tail | none
  return b

private def layout (header name fields : String) : Option Unit := do
  let tag := "typedef struct " ++ name ++ " {"
  let stop := "} " ++ name ++ ";"
  let lines := (header.splitOn "\n").dropWhile (· != tag)
  let (before,_::_) := lines.span (· != stop) | none
  let actual ← Scalar.Lexer.tokenize (String.intercalate "\n" before)
  let decl ← Scalar.Lexer.tokenize (tag ++ " " ++ fields)
  guard (actual == decl)

def library (clang : Bool) (header : String) : Option Library := do
  Elements.read header
  unless guardDefinitions header == some [hintedGuard,plainGuard] do none
  layout header "vv_slice" "const void *data; size_t len;"
  layout header "vv_bytes" "const uint8_t *data; size_t len;"
  layout header "vv_mutbytes" "uint8_t *data; size_t len;"
  layout header "vv_addr_range" "uintptr_t first,last;"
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
