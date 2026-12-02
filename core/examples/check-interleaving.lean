-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.Reference.Interleaving.Transfers

open Vive.Core Vive.Core.Reference

private def results := include_str "../std/tests/sync/results.vive"

private def writers := "private proc put in dst:mutbytes x:word ok = err =\n" ++
  "  bytes.write dst 0 u16be x ?\n  return ok\nend\n" ++
  "proc pair in a:mutbytes b:mutbytes x:word y:word ok = err =\n" ++
  "  parallel put a x | put b y -> yes no no no no\nyes: return ok\nno: return err\nend"

private def site (p : Checked) (name : String) : Result Unit := do
  let q ← p.procedure name
  let [pc] := Parallel.gates q | throw s!"expected a dispatch in '{name}'"
  match Interleaving.certify p q pc with
  | .ok _ => return ()
  | .error e => throw s!"{reprStr e}"

private def run (p : Checked) (name : String) (args : Slots) (memory : Memory)
    (allowed left : Bool) : Result (Bool × Slots × Memory) := do
  let q ← p.procedure name
  let grants := Vive.Runtime.Service.Grants.ofEntry q.decl.capabilities.entry.model
  let (banks,start) := Scheduler.privateBanks {protocols := grants.shared, memory}
    (Vive.System.initial args.size).toArray q.decl.locals.length
  let mut task := Scheduler.Task.active {frame := Machine.frame q args, held := grants.initial 17, banks}
  let mut world := start
  for _ in [:64] do
    if let .returned (.returned ok slots) .. := task then return (ok,slots,world.memory)
    let (next,updated) ← Scheduler.step p {} {admitParallel := allowed} (if left then 0 else 1) world task
    task := next
    world := updated
  throw s!"'{name}' did not return"

private def word (x : UInt64) : Option Value := some (.word x)

private def exercise : Result Unit := do
  let p ← Vive.Compiler.fromSource results
  site p "outcomes"
  site p "read_pair"
  site p "sum_point"
  let data ← Vive.Compiler.fromSource writers
  site data "pair"
  let source ← Vive.Compiler.fromSource (results.replace "unpack job id" "unpack job id\n  id = id +% 1")
  if (site source "outcomes").isOk then throw "a changed job payload earned the exact transfer certificate"
  for left in [false,true] do
    for (a,b,allowed,want) in [(0,0,true,39),(0,1,true,19),(1,0,true,290),(1,1,true,23),
                                (0,0,false,(10 : UInt64)-29)] do
      let (true,slots,_) ← run p "outcomes" #[word a,word b,none] {} allowed left | throw "missing result"
      unless (← readArg slots (.reg 2)) == want do throw "wrong worker outcomes"
    let (true,slots,_) ← run p "sum_byte" #[word 42,none] {} true left | throw "shared read refused"
    unless (← readArg slots (.reg 1)) == 86 do throw "aliased readers lost their input"
    for allowed in [false,true] do
      let (ok,slots,_) ← run p "sum_point" #[word 23,word 10,none] {} allowed left
      unless ok == allowed && slots[2]!.isSome == allowed do throw "wrong shared record exit"
      if ok then
        unless (← readArg slots (.reg 2)) == 66 do throw "local shared record references failed to join"
    let view := fun start len => some (Value.byteView ⟨0,start,len⟩)
    let m : Memory := {regions := #[⟨#[4,5,6,7,8,9]⟩]}
    for width in [1,2] do
      let args := #[view 1 2,view 3 width,word 0x1122,word 0x3344]
      let (ok,_,after) ← run data "pair" args m true left
      unless ok == (width == 2) && after.regions[0]!.data ==
        (if ok then #[4,0x11,0x22,0x33,0x44,9] else #[4,0x11,0x22,7,8,9]) do
        throw "disjoint writes or partial refusal changed the wrong bytes"

#eval IO.ofExcept exercise
