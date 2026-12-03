-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Trace
import Vive.Core.Reference.Interleaving.Waiting.Network.Completion

/-! Expose the exact observations of the public service interpreter,
with its prepared grants, vacant slots, byte data and fixed budget. -/
namespace Vive.Compiler.Service.Launch
open Core Reference Interleaving
open Runtime.Service (RunOptions)

def args (q : CheckedProc) : Slots := Array.replicate q.decl.args.length none
def memory (p : Checked) : Memory := {regions := p.byteData.map ByteArray.mk}

def text (q : CheckedProc) (out : Scheduler.Outcome) (ok : Bool) (slots : Slots) :=
  let rows := (Scheduler.physical slots out.banks).take q.decl.args.length
  Vive.Runtime.Service.observe (Runnable.grants q) ok ((rows,out.held.1.2),out.held.2) out.protocols

def encode (q : CheckedProc) (out : Scheduler.Outcome) : Result String :=
  match out.stop with
  | .fault message => .error message
  | .returned b slots => .ok (text q out b slots)

private def report (q : CheckedProc) (s : Result Stock) := do
  encode q (← Schedule.finish 100000 (← s))

private theorem reads (entry : Vive.Compiler.Service.entry g.declineAssembly = .ok (q,grants)) :
    run g cfg =
      let p := g.declineAssembly
      let s := Scheduler.boot q (args q) grants (memory p) 17
      report q (Schedule.run p cfg (policy cfg) s.1 s.2 (List.range' 0 100000)) := by
  obtain ⟨rfl,_⟩ := Waiting.Network.entry_inputs entry
  simp only [run,entry,bind,Except.bind]
  rw [Schedule.execute_eq]
  simp only [←List.range_eq_range',report,memory,args,policy]
  generalize Schedule.run _ _ _ _ _ _ = raw
  cases raw <;> rfl

def explore (g : Checked) (s : Domain) (done : Continue s (run g) f) : Build s f :=
  match found : entry g.declineAssembly with
  | .error why =>
    done s (.error why) (fun _ v => v) (fun _ _ => by simp [run,found,bind,Except.bind])
  | .ok (q,grants) =>
    let initial := Scheduler.boot q (args q) grants (memory g.declineAssembly) 17
    trace g.declineAssembly 0 100000 initial.1 initial.2 s fun t raw sub answer =>
      done t (report q raw) sub (fun cfg ok => by
        rw [reads found]
        exact congrArg (report q) (answer cfg ok))

/-- A finite response table, including a concrete configuration for each row. -/
def observations (g : Checked) : Profiles {} (run g) [] :=
  explore g {} (fun t x _ ok => Profiles.single t x ok) []

end Vive.Compiler.Service.Launch
