-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Trace
import Vive.Core.Reference.Interleaving.Authority.Service

/-! Expose the exact observations of the public service interpreter,
with its prepared grants, vacant slots, byte data and fixed budget. -/
namespace Vive.Compiler.Service.Launch
open Core Reference Interleaving
open Runtime.Service (RunOptions)

def initial (g : Checked) (q : CheckedProc) (grants : Runtime.Service.Grants) :=
  Scheduler.boot q (args q) grants (memory g) 17

def stock (g : Checked) (q : CheckedProc) (grants : Runtime.Service.Grants) (cfg : RunOptions) :=
  let s := initial g q grants
  play g 0 Worker.fuel s.1 s.2 cfg

def text (q : CheckedProc) (out : Scheduler.Outcome) (ok : Bool) (slots : Slots) :=
  let rows := (Scheduler.physical slots out.banks).take q.decl.args.length
  Vive.Runtime.Service.observe (Runnable.grants q) ok ((rows,out.held.1.2),out.held.2) out.protocols

def encode (q : CheckedProc) (out : Scheduler.Outcome) : Result String :=
  match out.stop with
  | .fault message => .error message
  | .returned b slots => .ok (text q out b slots)

def report (q : CheckedProc) (s : Result Stock) := do
  encode q (← Schedule.finish Worker.fuel (← s))

theorem reads (entry : Vive.Compiler.Service.entry g.declineAssembly name = .ok (q,grants)) :
    run g cfg name = report q (stock g.declineAssembly q grants cfg) := by
  obtain rfl := (Authority.entry_spec entry).issued
  simp only [run,runWith,entry,bind,Except.bind]
  rw [Schedule.execute_eq]
  simp only [stock,initial,play,←List.range_eq_range',report]
  generalize Schedule.run _ _ _ _ _ _ = raw
  cases raw <;> rfl

/-- Each reader projects the same checked entry and stock execution. -/
def observeStock (g : Checked) (invalid : String → α) (accept : CheckedProc → Result Stock → α)
    (cfg : RunOptions) : α :=
  match entry g.declineAssembly with
  | .error why => invalid why
  | .ok (q,grants) => accept q (stock g.declineAssembly q grants cfg)

def exploreStock (both : Split F) (g : Checked) (invalid : String → α) (accept : CheckedProc → Result Stock → α) (s : Domain)
    (done : Accept s (observeStock g invalid accept) F) : F s :=
  match found : entry g.declineAssembly with
  | .error why => done s (invalid why) (fun _ h => h) (fun _ _ => by simp only [observeStock,found])
  | .ok (q,grants) =>
    let start := initial g.declineAssembly q grants
    trace both g.declineAssembly 0 Worker.fuel start.1 start.2 s fun part raw sub seen =>
      done part (accept q raw) sub (fun cfg ok => by
        simp only [observeStock,found]
        exact congrArg (accept q) (seen cfg ok))

private theorem observed : run g cfg = observeStock g Except.error report cfg := by
  unfold observeStock
  split
  · rename_i _ missing
    simp [run,runWith,missing,bind,Except.bind]
  · exact reads (by assumption)

def explore (g : Checked) (s : Domain) (done : Continue s (run g) f) : Build s f :=
  exploreStock Profiles.collect g Except.error report s fun part answer sub seen =>
    done part answer sub (fun cfg ok => observed.trans (seen cfg ok))

/-- A finite response table, including a concrete configuration for each row. -/
def observations (g : Checked) : Profiles {} (run g) [] :=
  explore g {} (fun t x _ ok => Profiles.single t x ok) []

end Vive.Compiler.Service.Launch
