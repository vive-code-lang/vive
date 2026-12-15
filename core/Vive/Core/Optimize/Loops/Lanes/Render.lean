-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Access

namespace Vive.Core.Loops.Lanes

open IR (Arg)

private def scaledTerm (scale divisor : Nat) (word : Arg → String) (coordinate : String) : String :=
  let q := if divisor == 1 then coordinate else s!"({coordinate} / {word (.lit divisor.toUInt64)})"
  if scale == 1 then q else s!"({q} * {word (.lit scale.toUInt64)})"

private def scaled (s : Span) := scaledTerm s.scale s.divisor

def Origin.expr (origin : Origin) (arg : Arg → String) (fitted := false) :=
  match origin with
  | .word c => scaledTerm c.scale c.divisor arg (arg (.reg c.axis))
  | .cell i k =>
    let x := arg (.reg i)
    let n := arg (.lit k)
    if fitted then s!"({x} * {n})" else s!"({x} > UINT64_MAX / {n} ? UINT64_MAX : {x} * {n})"
  | .extent view => s!"({arg (.reg view)}).len"

/-- A preflighted index in target word arithmetic. -/
def Span.indexExpr (s : Span) (word : Arg → String) (lane : Option String := none) : String :=
  let cursor := word (.reg s.cursor)
  let term := scaled s word (lane.elim cursor fun n => s!"({cursor} + {n})")
  let start := s.base.elim term fun t => s!"({t.expr word true} + {term})"
  if s.offset == 0 then start else s!"({start} + {word (.lit s.offset.toUInt64)})"

/-- Byte length of the envelope for a nonempty fitted group, from its
    first addressed byte to the byte just beyond its final element. -/
private def envelope (s : Span) (bytes : Nat) (word : Arg → String) (count : String) : String :=
  if s.divisor == 1 && s.scale == bytes then
    if s.scale == 1 then count else s!"({count} * {word (.lit s.scale.toUInt64)})"
  else
    let cursor := word (.reg s.cursor)
    let final := s!"({cursor} + ({count} - 1))"
    s!"({scaled s word final} - {scaled s word cursor} + {word (.lit bytes.toUInt64)})"

def Span.envelopeExpr (s : Span) := envelope s s.layout.bytes

def RecordWindow.envelopeExpr (w : RecordWindow) := envelope w.first w.width

end Vive.Core.Loops.Lanes
