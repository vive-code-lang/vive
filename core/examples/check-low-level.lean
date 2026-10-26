import Vive.LowLevel

/-! A producer of low-level IR supplies named procedures with already-resolved
labels. Run `lake env lean examples/check-low-level.lean` from `core/`. -/
open Vive

private abbrev Procedure := Elaborate.SourceProc Standard.Ctx Standard.Op Standard.Cut
private abbrev Instr := Language.Instr Standard.Op Standard.Cut

private def heap (op : System.Op) (yes no : Nat) : Instr := .prim (.inl (.system op)) yes no
private def slot : Standard.Ctx := (([.vacant], {}), none, none)

private def buffer : Procedure := ⟨slot, (slot, slot), [
  heap (.allocate 0 (.lit 1)) 1 2,
  heap (.release 0) 3 3,
  .ret false,
  .ret true]⟩

private def runMain (proc : Procedure) (acquire : Bool) : Frontend.Result (Bool × Standard.Local × Standard.Shared 3) := do
  let p ← LowLevel.compileSource [("main", proc)]
  let e ← LowLevel.checkExecutable p
  let turns := List.replicate 3 (⟨[], true, (acquire, true), 1, ⟨none, false⟩⟩ : Language.Turn Standard.Event)
  let some (s, g) := Language.run (Standard.runtime 1 Standard.ticket) p.image
    (.active e.mainId 0 (e.initial 5)) e.shared turns | throw "fault"
  let some (result, x) := s.result? | throw "did not return"
  return (result, x, g)

private def bufferResult (acquire : Bool) := (runMain buffer acquire).toOption.map fun (b,x,_) =>
  (b, x.1.1.flatMap System.Row.terminalIds)

#guard bufferResult true == some (true, [(0,0)])
#guard bufferResult false == some (false, [])
#guard !(LowLevel.compileSource [("main", buffer), ("main", buffer)]).isOk

private def coldTable := LowLevel.compileSource [("main", buffer), ("slow", buffer)] (· == "slow")
#guard (coldTable.toOption.map (·.cold)) == some #[false, true]

-- Only the send end starts open. A direct send must take its failure edge
-- because the standalone host supplies no receiving peer.
private def sender : Procedure :=
  let start : Standard.Ctx := (([], .sender), none, none)
  let closed : Standard.Ctx := (([], {}), none, none)
  ⟨start, (closed, closed), [
    .prim (.inl (.channel (.send false (.word 7)))) 1 2,
    .prim (.inl (.channel (.close .tx))) 3 3,
    .prim (.inl (.channel (.close .tx))) 4 4,
    .ret true,
    .ret false]⟩

private def senderResult := (runMain sender true).toOption.map fun (b,_,g) => (b, g.1.2.ends)

#guard senderResult == some (false, {})

-- A library procedure may return a publication root to its caller. A complete
-- executable must observe the root instead of leaving that work outstanding.
private def forwardPublication : Procedure :=
  let ctx : Standard.Ctx := (([], {}), some .root, none)
  ⟨ctx, (ctx, ctx), [.ret true]⟩

private def forwarding := LowLevel.compileSource [("main", forwardPublication)]
#guard forwarding.isOk
#guard !(forwarding.bind fun p => (LowLevel.checkExecutable p).map fun _ => ()).isOk
