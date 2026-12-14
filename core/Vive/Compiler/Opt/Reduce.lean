import Vive.Compiler.Opt.Replay
import Vive.Core.DebugInfo

namespace Vive.Compiler.Opt
open Core Lean

private def bypass (blocks : Array Block) (first stop : Nat) : Option (Array Block) := do
  let next := fun (dst : Nat) => Id.run do
    let mut n := dst
    let mut seen : Std.HashSet Nat := {}
    while first ≤ n && n < stop do
      if seen.contains n then return none
      seen := seen.insert n
      let some target := blocks[n]!.success | return none
      n := target
    return some (if n < first then n else n - (stop-first))
  -- Entry must remain the first retained block.
  guard (first != 0 || next 0 == some 0)
  let mut result := #[]
  for h : i in [:blocks.size] do
    if i < first || i >= stop then
      let b := blocks[i]
      let yes ← b.success.mapM next
      let no ← b.refusal.mapM next
      result := result.push {b with success := yes, refusal := no}
  return result

/-- Adjacent procedure headers delimit candidate groups of source lines.
    A group can include other declarations. Relinking decides whether it can go. -/
private def sourceCuts (headers : Std.HashSet (String × Nat)) (m : ModuleImage) :
    List (Array Nat) :=
  let lines := Array.range (m.lines.size + 1)
  let groups := lines.filter fun i =>
    i == 0 || i == m.lines.size || headers.contains (m.origin, i+1)
  if groups.size > 2 && groups.size < lines.size then [groups, lines] else [lines]

/-- Keep source coordinates stable in the declarations and saved observations. -/
private def blank (m : ModuleImage) (first stop : Nat) : Option ModuleImage := Id.run do
  let mut lines := m.lines
  let mut changed := false
  for j in [first:stop] do
    if !lines[j]!.trim.isEmpty then
      lines := lines.set! j ""
      changed := true
  return if changed then some {m with lines} else none

/-- Accept only readmitted candidates that exhibit the original observation.
    Try large contiguous removals first, then individual instructions. -/
def minimize (input : Snapshot) (original : Snapshot.Linked) (checked : Root)
    (accept : Snapshot → Root → IO (Option Snapshot)) : IO (Snapshot × Snapshot.Linked) := do
  let some initial ← accept input checked | throw (IO.userError "input does not exhibit the requested symptom")
  let mut result := initial
  let mut linked := original
  -- Shrink the declaration witnesses first. Refreshing them regenerates the
  -- concrete closure, so do this only for a capture with no user graph edits.
  if (original.frames.map (·.blocks)) == input.frames.map (·.blocks) then
    let headers := Std.HashSet.ofList <|
      original.entry.program.procs.filterMap fun p => sourceLine? p.decl.location
    for m in [:input.modules.size] do
      for cuts in sourceCuts headers result.modules[m]! do
        let count := cuts.size - 1
        let mut size := count
        while size > 0 do
          let mut changed := false
          let mut i := 0
          while i < count do
            let start := cuts[i]!
            i := min count (i+size)
            let some image := blank result.modules[m]! start cuts[i]! | continue
            let trial := {result with modules := result.modules.set! m image}
            let .ok next := trial.link | continue
            if let some accepted ← accept {trial with frames := next.frames} next.entry then
              result := accepted
              linked := next
              changed := true
          -- Removing a caller can free an earlier declaration.
          if size > 1 || !changed then size := size / 2
  for a in [:result.frames.size] do
    let mut size := result.frames[a]!.blocks.size
    while size > 0 do
      let mut i := 0
      while i < result.frames[a]!.blocks.size do
        let body := result.frames[a]!.blocks
        if let some blocks := bypass body i (min body.size (i+size)) then
          let trial := {result with frames := result.frames.modify a fun f => {f with blocks}}
          if let .ok candidate := linked.admit trial.frames then
            if let some accepted ← accept trial candidate then
              result := accepted
              continue
        i := i+size
      size := size / 2
  return (result,linked)

end Vive.Compiler.Opt
