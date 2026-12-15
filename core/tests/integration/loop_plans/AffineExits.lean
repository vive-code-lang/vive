import Vive.Core.Optimize.EffectSummary
import Vive.Core.Optimize.Loops.Facts
import Vive.Compiler.Load
import Vive.Core.Optimize.Loops.Affine
import Vive.Core.Reference.Machine

open Vive.Core Vive.Core.Reference

private def program (rows cols : Nat) (priorColumn postTest : Bool) :=
  let before := if priorColumn then "col" else "row"
  let test := if postTest then "" else s!"test:\n  lt col {cols} else next\n"
  let back := if postTest then s!"lt col {cols} -> pixel next" else "jump test"
  s!"pub proc permute in target:owner col:word ok = err =
  locals row:word value:word at:word
  set row 0
row_test:
  lt row {rows} else done
  set value {before}
  set col 0
{test}pixel:
  mul at col 4
  add at at row
  owner.store target at value ?
  add col col 1
  {back}
next:
  add row row 1
  jump row_test
done:
  return ok
end"

private def check (rows cols : Nat) (priorColumn postTest : Bool) : IO Unit := do
  let graph ← IO.ofExcept (Vive.Compiler.fromSource (program rows cols priorColumn postTest))
  let p ← IO.ofExcept (graph.entry "permute")
  let info := Loops.discover p
  let effects := EffectPlan.build graph (InputPlan.analyze graph)
  let defs := Loops.Definitions.build p effects info
  let facts := info.regions.map defs.facts
  let projection : Loops.Affine.Projector p := ⟨effects,defs.slotTable⟩
  let (plans,_) := projection.project info facts
  let reordered := plans.any fun plan => plan.kind == .interchange || plan.kind == .tile
  unless reordered == (rows > 0 && cols > 0 && !priorColumn) do
    throw (IO.userError s!"incorrect reorder eligibility: rows={rows} cols={cols} prior={priorColumn}")
  let original := Array.replicate 16 (99 : UInt64)
  let frame := Machine.frame p #[some (.owner 0 original), some (.word 7)]
  let (out, _) ← IO.ofExcept (Machine.exec graph {} 256 frame [] {})
  let .returned true slots := out | throw (IO.userError "unexpected affine refusal")
  let .owner 0 result ← IO.ofExcept (liveAt slots 0) | throw (IO.userError "lost output")
  let visits := if postTest then max 1 cols else cols
  let mut expected := original
  for r in [:rows] do
    let value := if priorColumn then (if r == 0 then 7 else visits) else r
    for c in [:visits] do expected := expected.set! (4*c+r) value.toUInt64
  let finalCol := if rows == 0 then 7 else visits
  unless result == expected && (← IO.ofExcept (readArg slots (.reg 1))) == finalCol.toUInt64 do
    throw (IO.userError "incorrect source memory or final inner counter")

def LoopPlanCases.affineExits : IO Unit := do
  check 4 4 false false
  check 4 4 true false
  check 0 4 false false
  check 4 0 false true
  IO.println "Matched affine transpose, row-prefix carry, zero-row live-out, and zero-limit post-test."
