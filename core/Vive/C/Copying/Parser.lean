-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Copying.Model
import Vive.C.Reader

/-! Read the runtime helper signatures, ordered transfers, count
comparisons and element multipliers. Each memcpy must read and
write the corresponding endpoint, with the declared byte width. -/
namespace Vive.C.Copying

open Read

private def anchor : Read Anchor := do
  if ← accept "(memcpy)(dst,src,width);" then return .first
  skip "(memcpy)(dst+n-width,src+n-width,width);"
  return .last

private def smallCopyBytes (header : String) : Option Nat := do
  let matches_ := fun row : Substring => (row.dropPrefix? "enum { VV_SMALL_COPY_BYTES".toSubstring).isSome
  let row ← (Source.Rows.seek header matches_ {}).2
  guard (Source.Rows.seek header matches_ row.after).2.isNone
  let ts ← Scalar.Lexer.tokenize row.slice.toString
  complete (after "enum { VV_SMALL_COPY_BYTES =" number <* skip "};") ts

private def action : Read Action := do
  if ← accept "(memcpy)(dst,src,n);" then return .all
  if ← accept "(memcpy)(dst,src,element);" then return .element
  let k ← after "vv_copy_ends(dst,src,n," number
  skip "* element);"
  return .ends k

private def branch (small : Nat) : Read Branch := do
  let .symbol cmp ← after "if (count" next | failure
  let k ← number
  let test ← match cmp with
    | ">" => do
      if ← accept "&& n > VV_SMALL_COPY_BYTES" then pure (Compare.bothGt small)
      else pure .gt
    | ">=" => pure .ge
    | "==" => pure .eq
    | _ => failure
  return ⟨test,k,← after ")" action⟩

private def rules (small : Nat) : Read (List Branch) := do
  skip "uint8_t *dst = (uint8_t *)target; const uint8_t *src = (const uint8_t *)source;"
  skip "size_t n = count * element;"
  return (← branch small) :: (← many (after "else" (branch small)))

private def bytes := "uint8_t *dst, const uint8_t *src, size_t n"

def read (header : String) : Option Library := do
  let moves ← Read.function header "void" "vv_copy_ends" (bytes ++ ", size_t width") (many anchor)
  let cases ← Read.function header "void" "vv_copy_disjoint_elements"
    "void *target, const void *source, size_t count, size_t element" (rules (← smallCopyBytes header))
  let k ← Read.function header "void" "vv_copy_disjoint" bytes (after "vv_copy_disjoint_elements(dst,src,n," number <* skip ");")
  return ⟨moves,cases,k⟩

def expected : Library :=
  ⟨[.first,.last],[⟨.bothGt 64,16,.all⟩,⟨.gt,32,.ends 32⟩,⟨.gt,16,.ends 16⟩,
    ⟨.ge,8,.ends 8⟩,⟨.ge,4,.ends 4⟩,⟨.ge,2,.ends 2⟩,⟨.eq,1,.element⟩],1⟩

def Checked (header : String) := read header = some expected
instance : Decidable (Checked header) := by unfold Checked; infer_instance

end Vive.C.Copying
