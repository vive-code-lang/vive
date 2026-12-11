-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Owners.Runtime.Model
import Vive.C.Copying.Parser
import Vive.C.Scalar.Header.Tokens

/-! Parse the complete allocator, both forwarding functions and the
drop sequence from the supplied header. The selected observation
profile determines the descriptor layout and receipt callback.
The target represents size_t by an unsigned 64-bit word. -/
namespace Vive.C.Mapped.Owners.Runtime.Parser

open Scalar (Tokens)
open Scalar.Header (consume complete functionTokens)

private def expand : Tokens → Tokens
  | .name "sizeof" :: .symbol "(" :: .name "uint64_t" :: .symbol ")" :: rest => .unsigned 8 :: expand rest
  | .name "sizeof" :: .symbol "(" :: .symbol "*" :: .name "data" :: .symbol ")" :: rest => .unsigned 8 :: expand rest
  | .name "size_t" :: rest => .name "uint64_t" :: expand rest
  | .name "SIZE_MAX" :: rest => .unsigned (2^64-1) :: expand rest
  | t :: rest => t :: expand rest
  | [] => []

private def expression := Scalar.Parser.expression {}

private def check (ts : Tokens) : Option (Scalar.Expr × Tokens) := do
  let (e,ts) ← (consume "if (" ts).bind expression
  return (e,← consume ") return false;" ts)

private def test (ts : Tokens) : Option (Scalar.Expr × Tokens) := do
  let (head,_::rest) := ts.span (· != .symbol "?") | none
  let (e,[]) ← expression head | none
  return (e,rest)

private def flavor : String → Option Flavor
  | "VV_OVERWRITE_ALLOC" => some .overwrite
  | "vv_payload_calloc" => some .zeroed
  | _ => none

private def call (ts : Tokens) : Option (Request × Tokens) := do
  let .name name :: .symbol "(" :: ts := ts | none
  let (n,.symbol "," :: ts) ← expression ts | none
  let (s,.symbol ")" :: ts) ← expression ts | none
  return (⟨← flavor name,n,s⟩,ts)

private def publishedLength (ts : Tokens) : Option Scalar.Expr := do
  let (length,ts) ← (consume "*out = (vv_owner){.data = data, .len =" ts).bind expression
  complete "}; return true; }" ts
  return length

private def formals := "vv_owner *out, uint64_t words"

def allocate (header : String) : Option Acquire := do
  let raw ← functionTokens header "vv_owner_allocate" (formals ++ ", bool overwritten")
  let (limit,ts) ← check (expand raw)
  let (nonempty,ts) ← (consume "uint64_t *data =" ts).bind test
  let (use_,ts) ← (consume "(uint64_t*) vv_allocation_result(" ts).bind test
  let (yes,.symbol ":" :: ts) ← call ts | none
  let (no,ts) ← call ts
  let (bad,ts) ← (consume ") : NULL;" ts).bind check
  let length ← publishedLength ts
  return ⟨limit,nonempty,use_,yes,no,bad,length⟩

private def wrapper (header name : String) : Option Bool := do
  let ts ← functionTokens header name formals
  let .name mode :: rest ← consume "return vv_owner_allocate(out,words," ts | none
  complete "); }" rest
  if mode == "true" then some true else if mode == "false" then some false else none

private def profile (observe : Bool) (line : String) := if line == "#ifdef VV_OBSERVE_OWNERS" then some observe else none

private def layout (observe : Bool) (header : String) : Option Unit := do
  let tag := "typedef struct vv_owner {"
  let lines := (header.splitOn "\n").dropWhile (· != tag)
  let (block,_::_) := lines.span (· != "} vv_owner;") | none
  let text ← Scalar.Header.preprocessing (profile observe) [] [] block
  let extra := if observe then "bool issued; uint64_t bank, epoch;" else ""
  complete (tag ++ "uint64_t *data; size_t len;" ++ extra) (← Scalar.Lexer.tokenize text)

private def receipt (observe : Bool) (header : String) : Option Unit := do
  let ts ← functionTokens header "vv_owner_receipt" "vv_owner *owner" "void" (profile observe)
  let cb := if observe then "if (owner->issued) vive_record_receipt(owner->bank, owner->epoch);" else ""
  complete (cb ++ "(void)owner; }") ts

private def release : Tokens → Option (List Action)
  | [.symbol "}"] => some []
  | .name "vv_owner_receipt" :: .symbol "(" :: .name "owner" :: .symbol ")" :: .symbol ";" :: rest => do
    return .receipt :: (← release rest)
  | .name "VV_FREE" :: .symbol "(" :: .name "owner" :: .symbol "->" :: .name "data" :: .symbol ")" :: .symbol ";" :: rest => do
    return .free :: (← release rest)
  | .name "owner" :: .symbol "->" :: .name "data" :: .symbol "=" :: .name "NULL" :: .symbol ";" :: rest => do
    return .clearPointer :: (← release rest)
  | .name "owner" :: .symbol "->" :: .name "len" :: .symbol "=" :: .number 0 :: .symbol ";" :: rest => do
    return .clearLength :: (← release rest)
  | _ => none

def index (header : String) : Option Scalar.Expr := do
  let ts ← functionTokens header "vv_word_index" "uint64_t offset" "size_t"
  let (e,rest) ← expression (expand (← consume "return" ts))
  complete ";}" rest
  return e

def supply (header : String) : Option Supply := do
  let ts ← functionTokens header "vv_owner_from" "vv_owner *out, const uint64_t *words, size_t count"
  let (nonempty,ts) ← (consume "uint64_t *data = NULL; if (" (expand ts)).bind expression
  let (limit,ts) ← (consume "){" ts).bind check
  let (bytes,ts) ← (consume "uint64_t bytes =" ts).bind expression
  let (failed,ts) ← (consume "; data = (uint64_t *)vv_allocation_result(vv_payload_alloc(bytes));" ts).bind check
  let ts ← consume "vv_copy_disjoint_elements(data,words,count,sizeof *words); }" ts
  let length ← publishedLength ts
  return ⟨nonempty,limit,bytes,failed,length⟩

def library (observe : Bool) (header : String) : Option Library := do
  layout observe header
  receipt observe header
  let drop ← functionTokens header "vv_owner_drop" "vv_owner *owner" "void"
  return ⟨← index header,← supply header,← Copying.read header,← allocate header,← wrapper header "vv_owner_new",← wrapper header "vv_owner_overwrite",observe,← release drop⟩

end Vive.C.Mapped.Owners.Runtime.Parser
