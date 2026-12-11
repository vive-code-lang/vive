-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Copying.Model
import Vive.C.Scalar.Header.Tokens

/-! Read the runtime helper signatures, ordered transfers, count
comparisons and element multipliers. Each memcpy must read and
write the corresponding endpoint, with the declared byte width. -/
namespace Vive.C.Copying

open Scalar (Tokens)
open Scalar.Header (functionTokens consume complete)

private def ends : Nat → Tokens → Option (List Anchor)
  | _,[.symbol "}"] => some []
  | k+1,ts => do
    if let some rest := consume "(memcpy)(dst,src,width);" ts then return .first :: (← ends k rest)
    let rest ← consume "(memcpy)(dst+n-width,src+n-width,width);" ts
    return .last :: (← ends k rest)
  | _,_ => none

private def smallCopyBytes (header : String) : Option Nat := do
  let matches_ := fun row : Substring => (row.dropPrefix? "enum { VV_SMALL_COPY_BYTES".toSubstring).isSome
  let row ← (Source.Rows.seek header matches_ {}).2
  guard (Source.Rows.seek header matches_ row.after).2.isNone
  let .number n :: ts ← consume "enum { VV_SMALL_COPY_BYTES =" (← Scalar.Lexer.tokenize row.slice.toString) | none
  complete "};" ts
  return n

private def test (small : Nat) : String → Tokens → Option (Compare × Tokens)
  | ">", .symbol "&&" :: .name "n" :: .symbol ">" :: .name "VV_SMALL_COPY_BYTES" :: ts =>
    some (.bothGt small,ts)
  | ">", ts => some (.gt,ts)
  | ">=", ts => some (.ge,ts)
  | "==", ts => some (.eq,ts)
  | _, _ => none

private def action (ts : Tokens) : Option (Action × Tokens) := do
  if let some rest := consume "(memcpy)(dst,src,n);" ts then return (.all,rest)
  if let some rest := consume "(memcpy)(dst,src,element);" ts then return (.element,rest)
  let .number k :: rest ← consume "vv_copy_ends(dst,src,n," ts | none
  return (.ends k,← consume "* element);" rest)

private def branches (small : Nat) : Nat → Tokens → Option (List Branch)
  | n+1, .name "if" :: .symbol "(" :: .name "count" :: .symbol cmp :: .number k :: ts => do
    let (test,ts) ← test small cmp ts
    let (a,rest) ← action (← consume ")" ts)
    let r := Branch.mk test k a
    match rest with
    | [.symbol "}"] => return [r]
    | .name "else" :: tail => return r :: (← branches small n tail)
    | _ => none
  | _,_ => none

private def bytes := "uint8_t *dst, const uint8_t *src, size_t n"

def read (header : String) : Option Library := do
  let ts ← functionTokens header "vv_copy_ends" (bytes ++ ", size_t width") "void"
  let moves ← ends ts.length ts
  let ts ← functionTokens header "vv_copy_disjoint_elements"
    "void *target, const void *source, size_t count, size_t element" "void"
  let ts ← consume "uint8_t *dst = (uint8_t *)target; const uint8_t *src = (const uint8_t *)source;" ts
  let ts ← consume "size_t n = count * element;" ts
  let rules ← branches (← smallCopyBytes header) ts.length ts
  let ts ← functionTokens header "vv_copy_disjoint" bytes "void"
  let .number k :: rest ← consume "vv_copy_disjoint_elements(dst,src,n," ts | none
  complete ");}" rest
  return ⟨moves,rules,k⟩

def expected : Library :=
  ⟨[.first,.last],[⟨.bothGt 64,16,.all⟩,⟨.gt,32,.ends 32⟩,⟨.gt,16,.ends 16⟩,
    ⟨.ge,8,.ends 8⟩,⟨.ge,4,.ends 4⟩,⟨.ge,2,.ends 2⟩,⟨.eq,1,.element⟩],1⟩

def Checked (header : String) := read header = some expected
instance : Decidable (Checked header) := by unfold Checked; infer_instance

end Vive.C.Copying
