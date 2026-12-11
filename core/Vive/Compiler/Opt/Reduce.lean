import Vive.Compiler.Opt.Replay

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

/-- Accept only readmitted candidates that exhibit the original observation.
    Try large contiguous removals first, then individual instructions. -/
def minimize (input : Snapshot) (accept : Snapshot → Checked → IO (Option Snapshot)) : IO Snapshot := do
  let mismatch := IO.userError "input does not exhibit the requested symptom"
  let .ok original := input.link | throw mismatch
  let .ok checked := original.admit input.frames | throw mismatch
  let some initial ← accept input checked | throw mismatch
  let mut result := initial
  let mut linked := original
  -- Shrink the declaration witnesses first. Refreshing them regenerates the
  -- concrete closure, so do this only for a capture with no user graph edits.
  if (original.frames.map (·.blocks)) == input.frames.map (·.blocks) then
    for m in [:input.modules.size] do
      let mod := result.modules[m]!
      let mut size := mod.lines.size
      while size > 0 do
        let mut i := 0
        while i < mod.lines.size do
          let mut lines := result.modules[m]!.lines
          let mut changed := false
          for j in [i:min lines.size (i+size)] do
            if !lines[j]!.trim.isEmpty then
              lines := lines.set! j ""
              changed := true
          if changed then
            let trial := {result with modules := result.modules.modify m fun v => {v with lines}}
            if let .ok next := trial.link then
              if let some accepted ← accept {trial with frames := next.frames} next.source then
                result := accepted
                linked := next
          i := i+size
        size := size / 2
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
  return result

end Vive.Compiler.Opt
