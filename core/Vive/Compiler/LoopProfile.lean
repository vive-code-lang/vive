-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Select

namespace Vive.Compiler

open Core.Loops

private def number (s : String) : Except String Nat :=
  s.toNat?.elim (.error s!"expected a natural number, got '{s}'") .ok

private def kind (s : String) : Except String Kind := do
  let supported : List Kind := [.ordered,.span,.lanes,.affine,.channels,.structured,.short,.counted,.strip,
    .version,.copy,.repeatStore,.move,.countShifts,.byteRun,.record,.finiteFma,.linearFold,.counterCycle,
    .tableScan,.predicate,.stridePair,.equalFields]
  let some k := supported.find? fun k => ((reprStr k).splitOn ".").getLast! == s
    | throw s!"unknown loop offer '{s}'"
  return k

private def update (p : Policy) : String → List String → Except String Policy
  | "prices", [load,store,branch,call,convert,bytes] => do
    let prices : Prices := ⟨← number load, ← number store, ← number branch, ← number call,
      ← number convert, ← number bytes⟩
    if prices.instructionBytes == 0 then throw "instruction bytes must be positive"
    return {p with prices}
  | "growth", [bytes] => do return {p with growthBytes := some (← number bytes)}
  | "geometry", [vector,line,cache,registers] => do
    let t : Affine.TileTarget := ⟨← number vector, ← number line, ← number cache, ← number registers,
      (p.tileTarget.getD {}).transposeRates⟩
    if [t.vectorBytes,t.lineBytes,t.availableBytes,t.vectorRegisters].contains 0 then
      throw "target geometry must be positive"
    return {p with tileTarget := some t}
  | "transpose", bytes :: width :: fields => do
    let (fringe,cost) ← match fields with
      | [cost] => pure (none,cost)
      | [edges,cost] => do
        let e ← match edges with
          | "full" => pure (false,false) | "row" => pure (true,false)
          | "column" => pure (false,true) | "both" => pure (true,true)
          | _ => throw "unknown transpose edge geometry"
        pure (some e,cost)
      | _ => throw "expected a transpose width, optional edge geometry and cost"
    let rate : Affine.TileRate := ⟨← number bytes, ← number width, ← number cost, fringe⟩
    let t := p.tileTarget.getD {}
    if rate.elementBytes == 0 || rate.width == 0 || rate.cost == 0 ||
        t.transposeRates.any (fun old => old.elementBytes == rate.elementBytes && old.width == rate.width &&
          (old.fringe == fringe || old.fringe.isNone || fringe.isNone)) then
      throw "invalid or repeated transpose rate"
    return {p with tileTarget := some {t with transposeRates := rate :: t.transposeRates}}
  | "lanes", widths => do return {p with laneWidths := ← widths.mapM number}
  | "history", [pc,k,i,w,entries,attempts,commits,rejects,replay,scalar] => do
    let width ← if w == "*" then pure none else some <$> number w
    let key := (← number pc, ← kind k, ← number i, width)
    let h : History := ⟨← number entries, ← number attempts, ← number commits, ← number rejects,
      ← number replay, ← number scalar⟩
    if p.histories.contains key || h.entries == 0 || h.attempts > h.entries ||
        (h.attempts == 0 && h.committedGroups + h.rejectedGroups != 0) ||
        (h.rejectedGroups == 0 && h.replaySteps != 0) then
      throw s!"invalid or repeated history at {pc}"
    return {p with histories := p.histories.insert key h}
  | tag, _ => throw s!"invalid '{tag}' profile row"

/-- Each row supplies one procedure's prices, target geometry or observed
    group counts. Reading a profile requires only the normal compiler runtime. -/
def loopPolicy : IO PolicyFile := do
  let some path ← IO.getEnv "VIVE_LOOP_PROFILE" | return {}
  let mut file : PolicyFile := {}
  let mut seen : Std.HashSet (String × String × String) := {}
  for (raw,i) in (← IO.FS.readFile path).splitOn "\n" |>.zipIdx do
    let line := raw.trim
    if line.isEmpty || line.startsWith "#" then continue
    let at_ := s!"{path}:{i+1}"
    let tag :: proc :: target :: fields := (line.splitOn "\t").map String.trim |
      throw <| IO.userError s!"{at_}: expected tab-separated record, procedure and target"
    let key := (tag,proc,target)
    if proc == "*" && tag != "transpose" then throw <| IO.userError s!"{at_}: only transpose rates are target-wide"
    if tag != "history" && tag != "transpose" then
      if seen.contains key then throw <| IO.userError s!"{at_}: repeated {tag} for {proc}/{target}"
      seen := seen.insert key
    let pair := file.getD proc {}
    let p ← match target with
      | "c" => pure pair.c | "rust" => pure pair.rust
      | _ => throw <| IO.userError s!"{at_}: unknown loop target '{target}'"
    let priced ← IO.ofExcept ((update p tag fields).mapError fun msg => s!"{at_}: {msg}")
    file := file.insert proc (if target == "c" then {pair with c := priced} else {pair with rust := priced})
  return file

end Vive.Compiler
