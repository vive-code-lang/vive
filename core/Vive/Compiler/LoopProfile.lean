-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.Core.Optimize.Loops.Select

namespace Vive.Compiler

open Lean Core.Loops

deriving instance FromJson for History, Prices, Kind, Target, Affine.TileTarget

private structure Site where
  entry : Nat
  kind : Kind
  index : Nat
  width : Option Nat := none
  counts : History
  deriving FromJson

private structure Row where
  procedure : String
  target : Target
  prices : Option Prices := none
  growthBytes : Option Nat := none
  tileTarget : Option Affine.TileTarget := none
  laneWidths : Option (List Nat) := none
  sites : Option (List Site) := none
  deriving FromJson

/-- Import optional workload evidence once per export group. The default is
    portable static pricing. The checked graph and all eligibility predicates
    are independent of these inputs. -/
def loopPolicy : IO PolicyFile := do
  let some path ← IO.getEnv "VIVE_LOOP_PROFILE" | return {}
  let rows : List Row ← IO.ofExcept <| (Json.parse (← IO.FS.readFile path)) >>= fromJson?
  let mut file : PolicyFile := {}
  let mut seen : Std.HashSet (String × Target) := {}
  for r in rows do
    let key := (r.procedure,r.target)
    if seen.contains key then throw <| IO.userError s!"{path}: repeated target for {r.procedure}"
    seen := seen.insert key
    let prices := r.prices.getD {}
    if prices.instructionBytes == 0 then throw <| IO.userError s!"{path}: instructionBytes must be positive"
    let mut histories : Histories := {}
    for site in r.sites.getD [] do
      let h := site.counts
      let k := (site.entry, site.kind, site.index, site.width)
      if histories.contains k || h.entries == 0 || h.attempts > h.entries ||
          (h.attempts == 0 && h.committedGroups + h.rejectedGroups != 0) ||
          (h.rejectedGroups == 0 && h.replaySteps != 0) then
        throw <| IO.userError s!"{path}: invalid or repeated history for {r.procedure} at {site.entry}"
      histories := histories.insert k h
    if let some t := r.tileTarget then
      if [t.lineBytes,t.vectorBytes,t.availableBytes,t.vectorRegisters].contains 0 then
        throw <| IO.userError s!"{path}: target geometry must be positive"
    let policy : Policy := ⟨prices,r.growthBytes,histories,r.laneWidths.getD [],r.tileTarget⟩
    let pair := file.getD r.procedure {}
    file := file.insert r.procedure (if r.target == .c then {pair with c := policy} else {pair with rust := policy})
  return file

end Vive.Compiler
