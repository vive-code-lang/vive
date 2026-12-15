import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Compiler.Scheduler
import Vive.Core.Reference.Machine
import Vive.Standard

/-! Run `lake env lean examples/check-service.lean` to compare the current
editable pilot with its Lean witness, including every opcode and edge. -/
open Vive

-- Structural comparison of both instruction trees, including scoped view bodies.
deriving instance DecidableEq for Memory.Program, Vive.Core.IR.LaneOp, Vive.Core.IR.LaneWidth, Vive.Core.IR.Bin, System.VariantOp, System.Op,
  LinkProgram.Op, Interface.Settlement.Action, ProtocolLibrary.Op, AtomicLibrary.Op, Language.Instr

private instance : DecidableEq (Language.Instr Standard.Op Standard.Cut) := inferInstance
private instance : DecidableEq Standard.Ctx := inferInstance

private def matchesPilot (src : String) : Bool :=
  match Compiler.fromSource src >>= Compiler.Scheduler.project with
  | .error _ => false
  | .ok p =>
    let expected := Standard.source 713
    decide (p.image = expected.map Elaborate.SourceProc.blocks ∧
      p.core.map (fun f => (f.entry,f.exits)) = expected.map (fun f => (f.entry,f.exits))) &&
      (Model.Scheduler.checkExecutable p).isOk

private def service := include_str "service.vive"
#guard matchesPilot service
#guard matchesPilot (service.replace "  set packet 713" "  locals spare:owner\n  set packet 713")
#guard match Compiler.fromSource (service.replace "  set packet 713" "  locals source:word\n  set source 713\n  set packet source") with
  | .ok p => match Compiler.Scheduler.assess p with
    | .error e => e.pc == some 1 && e.reason.startsWith "instruction uses local slot"
    | .ok _ => false
  | .error _ => false

private def retry := include_str "service-retry.vive"
#guard ! (Compiler.fromSource retry).isOk
#guard (Compiler.fromSource (retry.replace "transaction.submit -> finish_applied abandon_attempt"
  "transaction.reconcile -> finish_applied abandon_attempt")).isOk

-- A total fork still runs both workers when a conditional launch
-- would be refused. The serial interpreter executes the lowered edges.
private def handoff : Frontend.Result Unit := do
  let p ← Compiler.fromSource (include_str "handoff.vive")
  let q ← p.procedure "main"
  let (.returned true slots,m) ← Core.Reference.Machine.exec p {admitParallel := false} 64
    (Core.Reference.Machine.frame q #[none,none]) [] {} | throw "total fork skipped the workers"
  unless slots.all Option.isNone && m.released == #[0,1] && m.held == 0 do
    throw "total fork lost a worker's allocation"

#eval IO.ofExcept handoff

-- A module can call a word-only helper while retaining its FIFO, publication
-- and transaction. Neither file can use the other's builtin imports.
private def checkModuleCalls : IO Unit := IO.FS.withTempDir fun dir => do
  let root := dir / "caller.vive"
  let lib := dir / "helper.vive"
  let caller := "import helper (assist)\nimport std.channel\nimport std.publication\n" ++
    "proc hold in n:word @tx @pub:writer @txn:fresh ok = err =\n" ++
    "  call assist -> done failed\ndone: return ok\nfailed: return err\nend"
  let helper := "pub proc assist cold in n:word ok = err =\nreturn ok\nend\n" ++
    "proc hold_txn in @txn:fresh ok = err =\nreturn ok\nend"
  let withTxn := fun source => "import std.transaction\n" ++ source
  let checkFiles := fun (a b : String) => do
    IO.FS.writeFile root a
    IO.FS.writeFile lib b
    return Compiler.fromFiles (← Source.load root) >>= Compiler.Scheduler.project
  let p ← IO.ofExcept (← checkFiles (withTxn caller) (withTxn helper))
  unless p.cold == #[false, true, false] do throw (IO.userError "lost cold procedure annotation")
  for (a, b) in [(caller, withTxn helper), (withTxn caller, helper)] do
    match ← checkFiles a b with
    | .ok _ => throw (IO.userError "builtin import leaked across files")
    | .error msg => unless msg.endsWith "requires 'import std.transaction'" do throw (IO.userError msg)

#eval checkModuleCalls

-- Forwarding Err preserves its payload on the successful edge.
private def returnedArm : IO Unit := do
  let src ← Compiler.load "../surface/tests/results/forwarded.vive"
  let (graph,_) ← IO.ofExcept (src.prepareRoots "constant_error")
  let p ← IO.ofExcept (Compiler.Scheduler.project graph)
  let id ← IO.ofExcept (Frontend.nameIndex "procedure" "constant_error" p.names)
  let some decl := p.core[id]? | throw (IO.userError "missing procedure")
  let x : Standard.Local := ((System.initial decl.entry.1.1.length,{owned := decl.entry.1.2}),none,none)
  let turns := List.replicate 10 (⟨[],true,(true,true),1,⟨none,false⟩⟩ : Language.Turn Standard.Event)
  let some (s,_) := Language.run (Standard.runtime 1 Standard.ticket) p.image
    (.active id 0 x) Standard.shared turns | throw (IO.userError "scheduler fault")
  let some (true,out) := s.result? | throw (IO.userError "missing return")
  let System.Val.variant v :: rest := out.1.1.map System.Row.val | throw (IO.userError "missing error arm")
  unless v.tag == 1 && v.payload == [20] && rest.all (· == .vacant) do
    throw (IO.userError "wrong result or live scratch slot")

#eval returnedArm
#guard (System.checkOp (.variant (.inject 0 [1,1] 2 [1])) [.vacant,.word]).isNone
#guard (System.checkOp (.variant (.openArm 0 1 [])) [.variant [1,1]]).isNone
