-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Matrix.Data
import Vive.C.Views.Region.Samples

/-!
# Reading the whole matrix preflight

The reader follows the outer direction test, the compressed
column walk and the output bound. Temporary names bind the
multiplication, addition, scale and each check. The constant
stride and upper cutoff are read separately from the C tokens.
-/

namespace Vive.C.Views.Region.Matrix

open Floating.Ambient.Reader
open Region.Parser (expect index unique many word)

namespace Reader

def header : Read String := expect "static VV_IEEE_NATIVE_LEAF bool" *> name

private def outer : Read Nat := do
  let r ← index
  expect "= UINT64_C(0); { uint64_t last = 0; int direction = 0; bool first = true; for (;;) {"
  expect s!"if (!(v{r} < v2)) break; uint64_t current = v{r};"
  expect "if (!first) { int d = (current > last) - (current < last);"
  expect "if (!d || (direction && direction != d)) return false; direction = d; } last = current; first = false;"
  return r

private def inner : Read Nat := do
  let c ← index
  expect s!"= UINT64_C(0); if (v{c} < v3)"
  expect "{"
  expect s!"const uint64_t preceding = v3 - v{c} - 1; v{c} = v3 - 1;"
  return c

def position (r c : Nat) : Read (Nat × Nat) := do
  let base ← index
  expect s!"= v{r} * v3;"
  let index_ ← index
  expect s!"= v{base} + v{c};"
  return (base,index_)

private def quotient (k : Nat) : Read UInt64 := do
  expect s!"if (preceding > v{k} /"
  let n ← word
  guard (n ≠ 0)
  expect ") return false;"
  return n

private def multiply (i : Nat) : Read (Nat × UInt64 × UInt64) := do
  expect s!"if (v{i} >"
  let max ← word
  expect ") return false;"
  let rhs ← index
  expect s!"= v{i} *"
  let scale ← word
  punct ";"
  return (rhs,max,scale)

private def end_ (n i : Nat) : Read UInt64 := do
  expect s!"if (v{i} > n{n} || n{n} - v{i} <"
  let width ← number
  guard (width < 2^31)
  expect ") return false;"
  return width.toUInt64

private def input (col pos : Nat) : Read (Nat × Window) := do
  let before ← quotient pos
  let (offset,max,scale) ← multiply pos
  let after ← quotient offset
  let width ← end_ 0 offset
  Region.Parser.advance col
  punct "}"
  return (offset,⟨before,max,scale,after,width⟩)

private def bounds : Read (Geometry × Shape) := do
  let r ← outer
  let c ← inner
  let (base,pos) ← position r c
  let (source,x) ← input c pos
  let (target,m,stride) ← multiply r
  let width ← end_ 1 target
  Region.Parser.advance r
  expect "} }"
  return (⟨r,c,base,pos,source,target⟩,⟨x,m,stride,width⟩)

def prefixGuard : Read (String × Geometry × Shape × List Nat) := do
  let fn ← header
  expect "(size_t n0, size_t n1, uint64_t v2, uint64_t v3, uint64_t *out4) {"
  let locals ← many (keyword "uint64_t" *> index <* punct ";")
  let (g,guard_) ← bounds
  guard (unique ([2,3] ++ locals) ∧ unique (4::g.positions) ∧ (4::g.positions) ⊆ locals)
  return (fn,g,guard_,locals)

def finishGuard := expect "v4 = v2; goto finished; finished: *out4 = v4; return true; }"

def preflight : Read (String × Geometry × Shape) := do
  let (fn,g,guard_,_) ← prefixGuard
  finishGuard
  return (fn,g,guard_)

end Reader

end Vive.C.Views.Region.Matrix
