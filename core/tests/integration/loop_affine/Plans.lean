import Vive.Core.Optimize.EffectSummary
import Vive.Core.Optimize.Loops.Facts
import Vive.Compiler.Load
import Vive.Core.Optimize.Loops.Affine
import Vive.Core.Optimize.CountedAccess

open Vive.Core

/-- Each plane is disjoint. A small unrolled kernel can interchange, while
    a larger one keeps its scalar order before building quadratic systems. -/
private def checkPairBudget (planes : Nat) (expected : Option String) : IO Unit := do
  let stores := String.join ((List.range planes).map fun i =>
    s!"  add at pixel {512*i}\n  bytes.store dst at 0 ?\n")
  let source := "proc fill in dst:mutbytes ok = err =\n  locals r:word c:word pixel:word at:word\n" ++
    "  set r 0\nrows: lt r 8 else done\n  set c 0\ncols: lt c 8 else next\n" ++
    "  mul pixel c 16\n  add pixel pixel r\n" ++ stores ++
    "  add c c 1\n  jump cols\nnext: add r r 1\n  jump rows\ndone: return ok\nend"
  let g ← IO.ofExcept (Vive.Compiler.fromSource source)
  let p ← IO.ofExcept (g.entry "fill")
  let info := Loops.discover p
  let effects := EffectPlan.build g (InputPlan.analyze g)
  let defs := Loops.Definitions.build p effects info
  let facts := info.regions.map defs.facts
  let projection : Loops.Affine.Projector p := ⟨effects,defs.slotTable⟩
  let reordered := (projection.select info facts).any (·.kind == .interchange)
  let assessments := projection.assess info facts
  unless reordered == expected.isNone && expected.all (fun why => assessments.any (·.reason == why)) do
    throw (IO.userError s!"incorrect unrolled-plane schedule for {planes} planes")

private def checkPacked (file : System.FilePath) : IO Unit := do
  let g ← Vive.Compiler.load file
  let effects := EffectPlan.build g (InputPlan.analyze g)
  for (name,expected) in [("permute",true),("permute_last",false)] do
    let p ← IO.ofExcept (g.procedure name)
    let info := Loops.discover p
    let defs := Loops.Definitions.build p effects info
    let projection : Loops.Affine.Projector p := ⟨effects,defs.slotTable⟩
    let plans := projection.select info (info.regions.map defs.facts)
    let packed := plans.any fun a => a.validates info projection && a.transposeCopy?.isSome
    unless packed == expected do throw (IO.userError s!"incorrect packed copy eligibility for {name}")

def LoopPlanCases.affine (file : String) : IO Unit := do
  checkPacked ((System.FilePath.mk file).withFileName "words.vive")
  let g ← Vive.Compiler.load file
  let effects := EffectPlan.build g (InputPlan.analyze g)
  for (name,kind) in [("transpose_band","tile"),("fill_columns","interchange"),
                      ("pointwise_pair","fusion"),("read_pairs","ordered"),
                      ("last_column_sample","interchange"),("row_pair","fusion"),
                      ("read_volume","interchange")] do
    let p ← IO.ofExcept (g.procedure name)
    let info := Loops.discover p
    let defs := Loops.Definitions.build p effects info
    let facts := info.regions.map defs.facts
    let projection : Loops.Affine.Projector p := ⟨effects,defs.slotTable⟩
    let plans := projection.select info facts
    let choices := plans.map (·.kindName)
    unless choices.contains kind do throw (IO.userError s!"{name}: expected {kind}, got {choices}")
  let tags ← IO.ofExcept (g.procedure "tag_digest")
  let ranged := (Loops.discover tags).regions.any fun region => Id.run do
    let some spine := Loops.Spine.read? tags region | return false
    let some loop := CountedAccess.Loop.ofSpine? spine (StoredWord.analyze tags) region
      (Thunk.mk fun _ => spine.unitTrip?) | return false
    return loop.needs.any (fun n => n matches .product _ 4 _ (.lit 4))
  unless ranged do throw (IO.userError "missing runtime bound on the tag table")
  let p ← IO.ofExcept (g.procedure "shifted_pair")
  let info := Loops.discover p
  let defs := Loops.Definitions.build p effects info
  let facts := info.regions.map defs.facts
  let projection : Loops.Affine.Projector p := ⟨effects,defs.slotTable⟩
  let plans := projection.select info facts
  if plans.any (·.kind == .fusion) then throw (IO.userError "fused a read of a future producer byte")
  checkPairBudget 2 none
  checkPairBudget 12 (some "affine dependence pair budget exceeded (144 > 128)")
