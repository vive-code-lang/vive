-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Element

/-! The optional direct path preserves an in-place field, copies its
    representation or transfers it through a different byte order. Its
    guard can specialize the captured word at zero. An aligned
    shift can also select a single source lane. -/
namespace Vive.C.Views.Mapping.Parser
open Read (skip after named)

private def zeroCapture : Read String := do
  let v ← after "if (" named
  skip "== 0)"
  return v

private def direct (g : Range) : Read Shortcut := do
  guard (g.iw == g.ow)
  if ← Read.accept s!"vv_copy_disjoint({g.target}.data, {g.source}.data, (size_t){g.size});" then
    return .memcpy
  let some _ ← optional start | return .identity
  scope g.iw do
    return .direct (← element false g.source g.iw) (← element true g.target g.ow)

private def lane (g : Range) : Read Faster := do
  let key ← after "if ((" named
  skip s!"& 7) == 0 && {key} < {g.iw*8})"
  skip "{ const size_t lane ="
  let reversed ← Read.accept s!"{g.iw-1} -"
  skip s!"({key} >> 3);"
  start
  skip s!"{g.target}.data[i] = {g.source}.data[i * {g.iw} + lane];"
  return ⟨some key,.lane g.iw reversed,← output g⟩

private def select (g : Range) : Read Faster := do
  let when_ ← optional zeroCapture
  let op ← after "{" (direct g)
  return ⟨when_,op,← output g⟩

def parse : Read Plan := do
  let g ← guard_
  let short ← optional (lane g <|> select g)
  let (src,dst,b) ← loop g
  let exit ← output g
  guard (short.all (·.exit == exit))
  return ⟨g,src,dst,short,b,exit,← Read.label⟩

end Vive.C.Views.Mapping.Parser
