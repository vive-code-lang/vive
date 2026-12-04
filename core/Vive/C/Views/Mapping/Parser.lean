-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Element

/-! The optional direct path either copies the same representation
    or transfers each element through a different byte order. Its
    guard can specialize the captured word at zero. An aligned
    shift can also select a single source lane. -/
namespace Vive.C.Views.Mapping.Parser
open Scalar (Tokens)
open Scalar.Header (consume)

private def zeroCapture (ts : Tokens) : Option (String × Tokens) := do
  let (v,rest) ← name (← consume "if (" ts)
  return (v,← consume "== 0)" rest)

private def direct (g : Range) (ts : Tokens) : Option (Shortcut × Tokens) := do
  guard (g.iw = g.ow)
  if let some rest := consume s!"vv_copy_disjoint({g.target}.data, {g.source}.data, (size_t){g.size});" ts then
    return (.memcpy,rest)
  let (body,tail) ← scope g.iw (← start ts)
  let (src,rest) ← element false g.source g.iw body
  let (dst,[]) ← element true g.target g.ow rest | none
  return (.direct src dst,tail)

private def lane (g : Range) (ts : Tokens) : Option (Faster × Tokens) := do
  let (key,ts) ← name (← consume "if ((" ts)
  let rest ← consume s!"& 7) == 0 && {key} < {g.iw*8})" ts
  let rest ← consume "{ const size_t lane =" rest
  let reversed := consume s!"{g.iw-1} -" rest
  let rest ← consume s!"({key} >> 3);" (reversed.getD rest)
  let rest ← consume s!"{g.target}.data[i] = {g.source}.data[i * {g.iw} + lane];" (← start rest)
  let (exit,rest) ← output g rest
  return (⟨some key,.lane g.iw reversed.isSome,exit⟩,rest)

private def select (g : Range) (ts : Tokens) : Option (Faster × Tokens) := do
  let when_ := zeroCapture ts
  let (op,rest) ← direct g (← consume "{" ((when_.map Prod.snd).getD ts))
  let (exit,rest) ← output g rest
  return (⟨when_.map Prod.fst,op,exit⟩,rest)

def parse (ts : Tokens) : Option (Plan × Tokens) := do
  let (g,rest) ← guard_ ts
  let short := lane g rest <|> select g rest
  let (src,dst,b,tail) ← loop g ((short.map Prod.snd).getD rest)
  let (exit,tail) ← output g tail
  let .name fallback :: .symbol ":" :: _ := tail | none
  guard (short.all (fun x => x.1.exit == exit))
  return (⟨g,src,dst,short.map Prod.fst,b,exit,fallback⟩,tail)

end Vive.C.Views.Mapping.Parser
