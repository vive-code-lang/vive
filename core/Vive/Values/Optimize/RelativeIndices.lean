import Vive.Values.IR.Program

namespace Vive.Values.RelativeIndices

private def addBase? (p : CheckedProc) (pc : Nat) (sum offset : Arg) : Option Arg := do
  let .reg dst := sum | none
  let .step (.bin .add written a b) .. ← p.code[pc]? | none
  guard (written == dst)
  if a == offset then return b
  guard (b == offset)
  return a

private def input? (p : CheckedProc) (values : List Nat) : Arg → Option Arg
  | .lit n => some (.lit n)
  | .reg i => Id.run do
    let word := fun k => values.contains k && (p.decl.args[k]?).any (fun s => s.live && s.ty == .word)
    if word i then return some (.reg i)
    -- A value formal is copied into its private writable slot on entry.
    for instr in p.code do
      match instr with
      | .step (.set dst (.reg src)) .. =>
        if dst == i && word src then return some (.reg src)
      | _ => break
    return none

/-- Two checked offsets added to a common base suggest a span. The emitter tests
    the relative values at the access itself, so the hint is valid across joins.
    Only literals and preserved live word inputs can be read by the added test. -/
def span? (p : CheckedProc) (values : List Nat) (pc : Nat) (left right : Arg) : Option (Arg × Arg) := do
  guard (4 ≤ pc)
  let .step (.cmp .lt i count) .. ← p.code[pc-4]? | none
  let .step (.cmp .lt j other) .. ← p.code[pc-3]? | none
  guard (count == other)
  let base ← addBase? p (pc-2) left i
  let second ← addBase? p (pc-1) right j
  guard (base == second)
  return (← input? p values base, ← input? p values count)

end Vive.Values.RelativeIndices
