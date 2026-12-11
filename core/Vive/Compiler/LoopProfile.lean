-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Policy
import Std.Data.HashSet

namespace Vive.Compiler

open Core.Loops

private def number (s : String) : Except String Nat :=
  s.toNat?.elim (.error s!"expected a natural number, got '{s}'") .ok

private def kind (s : String) : Except String Kind := do
  let some k := Kind.parse? s | throw s!"unknown loop offer '{s}'"
  return k

private def update (p : Policy) : String → List String → Except String Policy
  | "prices", [load,store,branch,call,convert,bytes] => do
    let prices : Prices := ⟨← number load, ← number store, ← number branch, ← number call,
      ← number convert, ← number bytes⟩
    if prices.instructionBytes == 0 then throw "instruction bytes must be positive"
    return {p with prices}
  | "growth", [bytes] => do return {p with growthBytes := some (← number bytes)}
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

/-- Release the file's reference before updating the nested history table.
    Inlining lets the compiler delay the erase until after the update. -/
@[noinline] private def takePolicy (file : PolicyFile) (proc : String) :=
  (file.getD proc {}, file.erase proc)

/-- Each row supplies one procedure's prices, replay widths or observed
    group counts. Reading a profile requires only the normal compiler runtime. -/
private def parseProfile (path text : String) : IO PolicyFile := do
  let mut file : PolicyFile := {}
  let mut seen : Std.HashSet (String × String × String) := {}
  for (raw,i) in text.splitOn "\n" |>.zipIdx do
    let line := raw.trim
    if line.isEmpty || line.startsWith "#" then continue
    let at_ := s!"{path}:{i+1}"
    let tag :: proc :: target :: fields := (line.splitOn "\t").map String.trim |
      throw <| IO.userError s!"{at_}: expected tab-separated record, procedure and target"
    let key := (tag,proc,target)
    if proc == "*" then throw <| IO.userError s!"{at_}: expected a procedure name"
    if tag != "history" then
      if seen.contains key then throw <| IO.userError s!"{at_}: repeated {tag} for {proc}/{target}"
      seen := seen.insert key
    unless target == "c" do throw <| IO.userError s!"{at_}: unknown loop target '{target}'"
    let (prior,rest) := takePolicy file proc
    let priced ← IO.ofExcept ((update prior tag fields).mapError fun msg => s!"{at_}: {msg}")
    file := rest.insert proc priced
  return file

def loadLoopProfile (saved : Option String := none) : IO (PolicyFile × Option String) := do
  if let some path ← IO.getEnv "VIVE_LOOP_PROFILE" then
    let text ← IO.FS.readFile path
    return (← parseProfile path text, some text)
  if let some text := saved then return (← parseProfile "snapshot profile" text, saved)
  return ({},none)

def loopPolicy : IO PolicyFile := return (← loadLoopProfile).1

end Vive.Compiler
