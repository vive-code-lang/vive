-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Ordered.Data
import Vive.C.Views.Region.Ordered.Directives
import Vive.C.Views.Region.Matrix.Parser
import Vive.Compiler.Correspondence.ProviderEquality

/-!
Read the complete ordered matrix helper, including both guards, postlude loads, arithmetic expression and store. Both loops use the same expression and carry their own vectorization directive.
-/

namespace Vive.C.Views.Region.Ordered

open IEEE
open Floating.Ambient.Reader

open Region.Parser (expect index unique)
namespace Reader

private def zeroCheck (w : Nat) := expect s!"if (UINT64_C(0) > n1 || n1 - UINT64_C(0) < {w}) return false;"

private def opening (w : Nat) : Read Nat := do
  let i ← index
  expect s!"= UINT64_C(1); if (v{i} < v2)"
  punct "{"
  expect s!"const uint64_t preceding = v2 - v{i} - 1; v{i} = v2 - 1;"
  zeroCheck w
  return i

private def bound (i w : Nat) : Read Nat := do
  expect s!"if (preceding > v{i} / UINT64_C(1)) return false;"
  expect s!"if (v{i} > UINT64_C({(-1 : UInt64) / w.toUInt64})) return false;"
  let off ← index
  expect s!"= v{i} * UINT64_C({w}); if (preceding > v{off} / UINT64_C({w})) return false;"
  expect s!"if (v{off} > n1 || n1 - v{off} < {w}) return false;"
  return off

private def window (w : Nat) : Read (Nat × Nat) := do
  let i ← opening w
  let off ← bound i w
  zeroCheck w
  Region.Parser.advance i
  punct "}"
  return (i,off)

private def load_ (k : Matrix.Kernel) (s : Region.Parser.Scope) (rank off : Nat) : Read (Nat × Load) := do
  let endian := if k.outputBig then "VV_BIG_WORD" else "VV_LITTLE_WORD"
  expect s!"v{rank} = UINT64_C(1); ordered_loop while (v{rank} < v2)"
  punct "{"
  let first ← Region.Parser.place s.locals .word
  expect s!"= {endian}({k.p.width}, ((const {s.alias} *)(const void *)p1)[UINT64_C(0)]);"
  let sample ← Region.Parser.element s rank
  guard (sample.big == k.outputBig && sample.offset == off && sample.stream == 1)
  return (first,sample)

private def inputs (k : Matrix.Kernel) (s : Region.Parser.Scope) (first : Nat) (sample : Load) : Read Unit := do
  expect s!"v{k.sum} = {Region.Parser.fromBits k.p}(v{first});"
  let elem ← Region.Parser.castSample s sample
  guard (elem.value = k.sample)

private def formula (k : Matrix.Kernel) : Read Unit := do
  expect s!"v{k.tmp} ="
  let names := [s!"v{k.sum}",s!"v{k.sample}"]
  let expr ← Floating.Ambient.Formula.checked ⟨k.p,[.fp k.p,.fp k.p],some names⟩ .number
  guard (expr == k.expr)
  punct ";"

private def output (k : Matrix.Kernel) (s : Region.Parser.Scope) (rank : Nat) : Read Nat := do
  let endian := if k.outputBig then "VV_BIG_WORD" else "VV_LITTLE_WORD"
  let out ← Region.Parser.place s.locals .word
  expect s!"= {Region.Parser.toBits k.p}(v{k.tmp}); (({s.alias} *)(void *)p1)[UINT64_C(0)] = {endian}({k.p.width}, v{out});"
  Region.Parser.advance rank
  punct "}"
  return out

private def step_ (k : Matrix.Kernel) (s : Region.Parser.Scope) (rank off : Nat) : Read Final := do
  let (first,sample) ← load_ k s rank off
  inputs k s first sample
  formula k
  let out ← output k s rank
  guard (unique [rank,off,first,sample.raw,out,4] && s.locals.contains (.word,rank))
  return ⟨rank,off,first,sample.raw,out⟩

def parse (p : Precision) : Read (Matrix.Kernel × Final) := do
  let alias ← Region.Parser.packedAlias p
  let (req,g,shape,locals) ← Matrix.Reader.prefixGuard
  let (rank,off) ← window (bytes p)
  guard (rank ∈ locals ∧ off ∈ locals)
  Matrix.Reader.finishGuard
  let (k,s) ← Matrix.Reader.startData true p alias req g shape
  let finish ← step_ k s rank off
  Matrix.Reader.finishData
  return (k,finish)

def kernel := complete (parse .binary32 <|> parse .binary64)

end Reader

structure Binding (text : String) where
  pieces : Sections
  exact_ : pieces.source = text
  kernel : Matrix.Kernel
  final : Final
  marked : Marked
  directives : marked.original = pieces.helpers
  symbol : String
  parsed : Reader.kernel marked.mark = some (kernel, final)
  shape : Matrix.valid kernel
  header : Parser.signature pieces.header = some (symbol,Matrix.Reader.parameters)
  invokes : Matrix.Reader.dispatch kernel pieces.decision = some ()

def identify (text : String) : Option (Binding text) := do
  let ⟨parts,eq⟩ ← Region.Parser.sections text
  let ⟨marked,found⟩ ← markers parts.helpers
  match parsed : Reader.kernel marked.mark,head : Region.Parser.signature parts.header with
  | some (k,final),some (name,ps) =>
    if ok : Matrix.valid k ∧ ps = Matrix.Reader.parameters ∧ Matrix.Reader.dispatch k parts.decision = some () then
      return ⟨parts,eq,k,final,marked,found,name,parsed,ok.1,ok.2.1 ▸ head,ok.2.2⟩
    none
  | _,_ => none

end Vive.C.Views.Region.Ordered
