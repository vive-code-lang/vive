-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Owners.Runtime.Model
import Vive.C.Copying.Parser
import Vive.C.Reader

/-! Parse the complete allocator, both forwarding functions and the
drop sequence from the supplied header. The selected observation
profile determines the descriptor layout and receipt callback.
The target represents size_t by an unsigned 64-bit word. -/
namespace Vive.C.Mapped.Owners.Runtime.Parser

open Scalar (Tokens)
open Read (skip after arg)

private def expand : Tokens → Tokens
  | .name "sizeof" :: .symbol "(" :: .name "uint64_t" :: .symbol ")" :: rest => .unsigned 8 :: expand rest
  | .name "sizeof" :: .symbol "(" :: .symbol "*" :: .name "data" :: .symbol ")" :: rest => .unsigned 8 :: expand rest
  | .name "size_t" :: rest => .name "uint64_t" :: expand rest
  | .name "SIZE_MAX" :: rest => .unsigned (2^64-1) :: expand rest
  | t :: rest => t :: expand rest
  | [] => []

private def check : Read Scalar.Expr := arg "if (" <* skip ") return false;"

private def test : Read Scalar.Expr := fun ts => do
  let (head,_::rest) := ts.span (· != .symbol "?") | none
  return (← Read.complete (Scalar.Parser.expression {}) head,rest)

private def call : Read Request := do
  let mode ← (skip "VV_OVERWRITE_ALLOC" *> pure Flavor.overwrite) <|>
    (skip "vv_payload_calloc" *> pure Flavor.zeroed)
  let n ← arg "("
  let s ← arg ","
  skip ")"
  return ⟨mode,n,s⟩

private def publishedLength : Read Scalar.Expr :=
  arg "*out = (vv_owner){.data = data, .len =" <* skip "}; return true;"

private def formals := "vv_owner *out, uint64_t words"

def allocate (header : String) : Option Acquire :=
  Read.function header "bool" "vv_owner_allocate" (formals ++ ", bool overwritten") do
    modify expand
    let limit ← check
    let nonempty ← after "uint64_t *data =" test
    let use_ ← after "(uint64_t*) vv_allocation_result(" test
    let yes ← call
    let no ← after ":" call
    let bad ← after ") : NULL;" check
    return ⟨limit,nonempty,use_,yes,no,bad,← publishedLength⟩

private def wrapper (header name : String) : Option Bool :=
  Read.function header "bool" name formals do
    skip "return vv_owner_allocate(out,words,"
    (skip "true);" *> pure true) <|> (skip "false);" *> pure false)

private def profile (observe : Bool) (line : String) := if line == "#ifdef VV_OBSERVE_OWNERS" then some observe else none

private def layout (observe : Bool) (header : String) : Option Unit :=
  let extra := if observe then "bool issued; uint64_t bank, epoch;" else ""
  Scalar.Header.structLayout header "vv_owner" ("uint64_t *data; size_t len;" ++ extra) (profile observe)

private def receipt (observe : Bool) (header : String) : Option Unit := do
  let ts ← Scalar.Header.functionTokens header "vv_owner_receipt" "vv_owner *owner" "void" (profile observe)
  let cb := if observe then "if (owner->issued) vv_rt_record_receipt(owner->bank, owner->epoch);" else ""
  Scalar.Header.complete (cb ++ "(void)owner; }") ts

private def release : Read Action :=
  (skip "vv_owner_receipt(owner);" *> pure .receipt) <|>
  (skip "VV_FREE(owner->data);" *> pure .free) <|>
  (skip "owner->data = NULL;" *> pure .clearPointer) <|>
  (skip "owner->len = 0;" *> pure .clearLength)

def index (header : String) : Option Scalar.Expr :=
  Read.function header "size_t" "vv_word_index" "uint64_t offset" do
    modify expand
    arg "return" <* skip ";"

def supply (header : String) : Option Supply :=
  Read.function header "bool" "vv_owner_from" "vv_owner *out, const uint64_t *words, size_t count" do
    modify expand
    let nonempty ← arg "uint64_t *data = NULL; if ("
    let limit ← after "){" check
    let bytes ← arg "uint64_t bytes ="
    let failed ← after "; data = (uint64_t *)vv_allocation_result(vv_payload_alloc(bytes));" check
    skip "vv_copy_disjoint_elements(data,words,count,sizeof *words); }"
    return ⟨nonempty,limit,bytes,failed,← publishedLength⟩

def library (observe : Bool) (header : String) : Option Library := do
  layout observe header
  receipt observe header
  let drop ← Read.function header "void" "vv_owner_drop" "vv_owner *owner" (Read.many release)
  return ⟨← index header,← supply header,← Copying.read header,← allocate header,← wrapper header "vv_owner_new",← wrapper header "vv_owner_overwrite",observe,drop⟩

end Vive.C.Mapped.Owners.Runtime.Parser
