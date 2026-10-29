import Vive.Values.Run
import Vive.Values.Reference.FrameOccupancy.Certificate

open Vive.Values Vive.Values.Reference

private def run (program : Checked) (proc : CheckedProc) (args : Slots) (policy : RunPolicy) :
    IO (Bool × Slots × Memory) := do
  let (result,mem) ← IO.ofExcept <| Machine.exec program policy 32 (Machine.frame proc args) [] {}
  let .returned edge slots := result | throw (IO.userError "unexpected fault")
  return (edge, slots, mem)

def main (args : List String) : IO Unit := do
  let [file, outside] := args | throw (IO.userError "expected resource fixture and existing call fixture")
  let source ← readProgram file
  let program ← IO.ofExcept (check source)
  let transfer ← IO.ofExcept (Machine.findProc program "transfer")
  let route ← IO.ofExcept (Machine.findProc program "route")
  let joined ← IO.ofExcept (Machine.findProc program "scalar_join")
  for proc in [transfer, route, joined] do
    let some certificate := FrameOccupancy.certify? source proc | throw (IO.userError s!"no certificate for {proc.decl.name}")
    IO.println s!"{proc.decl.name}: certified {proc.code.size} instructions, {((certificate.val 0).size)} entry slots"
    if proc.decl.name == "scalar_join" then
      let index ← IO.ofExcept (Check.slotIndex proc.decl "maybe")
      unless (List.range proc.code.size).any (fun pc => (certificate.val pc)[index]? == some .maybeScalar) do
        throw (IO.userError "the two incoming scalar states did not meet")
  for n in [0, 2, 17] do
    for deny in [false,true] do
      let policy : RunPolicy := { denyAttempt := if deny then some 0 else none }
      let (edge, slots, mem) ← run program transfer #[some (.word n)] policy
      let succeeds := n == 0 || !deny
      unless edge == succeeds && slots.size == 3 && slots[1]?.join.isNone && slots[2]?.join.isNone &&
          mem.held == 0 && mem.attempts == (if n == 0 then 0 else 1) &&
          mem.released == (if succeeds then #[0] else #[]) do
        throw <| IO.userError s!"owner {n}/{deny}: {edge}, releases {repr mem.released}"
      IO.println s!"owner n={n} deny={deny} returned={edge} releases={repr mem.released}"
  for choice in [0,1] do
    let (edge, slots, mem) ← run program route #[some (.opaque "File" 41), some (.word choice), none] {}
    let sent := choice != 0
    let preserved : Nat := if sent then 2 else 0
    let emptied : Nat := if sent then 0 else 2
    let some (Value.opaque family token) := slots[preserved]?.join | throw (IO.userError "file disappeared")
    unless edge == sent && family == "File" && token == 41 && slots[emptied]?.join.isNone &&
        slots[3]?.join.isNone && mem.hostReleased.isEmpty do
      throw (IO.userError s!"file {choice}: wrong exit, slot or handle")
    IO.println s!"file {choice}: returned={edge}, File/{token} in slot {preserved}, local empty"
  for choice in [0,1] do
    for deny in [false,true] do
      let policy : RunPolicy := { denyAttempt := if deny then some 0 else none }
      let (edge,slots,mem) ← run program joined #[some (.word 77), some (.word choice)] policy
      let scalar : Option UInt64 := match slots[2]?.join with | some (Value.word n) => some n | _ => none
      let kept := choice != 0 && !deny
      unless edge == !deny && scalar == (if kept then some 77 else none) && slots[3]?.join.isNone &&
          mem.held == 0 && mem.released == (if deny then #[] else #[0]) do
        throw (IO.userError s!"joined scalar {choice}/{deny}: wrong value, owner, or exit")
      IO.println s!"joined scalar {choice}/{deny}: returned={edge}, maybe={repr scalar}, owner empty"
  let other ← readProgram outside
  let callee ← IO.ofExcept ((check other).bind (Machine.findProc · "main"))
  unless (FrameOccupancy.certify? other callee).isNone do
    throw (IO.userError "procedure with calls unexpectedly got a resource-only certificate")
  IO.println "ordinary checker admitted the existing call fixture, outside the certificate"
