-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Expression

namespace Vive.Core.Loops.Lanes

/-- One lap consumes or produces a field of a wrapping little-endian word. -/
inductive WordAction where
  | fold (reduction : Reduction)
  | emit (word : Arg)

structure PackedWord where
  span : Span
  action : WordAction

def PackedWord.lanes (word : PackedWord) := 8 / word.span.layout.bytes

/-- When the address also depends on a separate origin, amortize the
    clipped-range setup over complete words and resume at the tail. -/
def PackedWord.period? (word : PackedWord) : Option Nat :=
  if word.span.base.isSome then some word.lanes else none

/-- The source moves by a whole field and the shift moves by the
    corresponding number of bits. All positions wrap modulo 64. -/
private def Body.wordPosition (body : Body) (span : Span) (v : Value) : Bool := Id.run do
  unless span.contiguous && (span.layout matches .u8 | .u16le | .u32le) do return false
  let some (.binary op a b) := body.node? v | return false
  let cursor := Value.input span.cursor
  let size := 8 * span.layout.bytes
  let bits := Value.literal size.toUInt64
  return match op with
  | .mul => (a == cursor && b == bits) || (b == cursor && a == bits)
  | .shl => a == cursor && b == .literal size.log2.toUInt64
  | _ => false

def Body.wordFold? (body : Body) (r : Reduction) : Option PackedWord := do
  guard r.op.packsFlags
  guard (body.reads.size == 1)
  let .binary .shl cell pos ← body.node? r.value | none
  let .read span ← body.node? cell | none
  guard (body.wordPosition span pos)
  return ⟨span,.fold r⟩

def Body.wordStore? (body : Body) : Option (Span × Value) := do
  guard body.reads.isEmpty
  let (span,cell) ← body.singleStore?
  let .binary .band a b ← body.node? cell | none
  let mask := Value.literal span.layout.maxValue
  let field ← if b == mask then some a else if a == mask then some b else none
  let .binary .shr word pos ← body.node? field | none
  guard (body.wordPosition span pos)
  return (span,word)

end Vive.Core.Loops.Lanes
