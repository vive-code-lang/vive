-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.PlainStack
import Vive.Compiler.Optimization.Local

/-! When the last scheduling instruction disappears, the ordinary
caller dispatches to the serial interpreter. Every reached tick of
the resulting simple worker gives the same slot and memory outcome. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving (hit)
variable {p q : Checked} {b : Context} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {s : Slots} {w : World}
variable {pc i j y n k d : Nat} {held : Standard.Local} {ls rs : Rows} {flag : Bool} {x : Arg}
variable {full : Mask}
open Machine

def data (out : Scheduler.Outcome) := (out.stop,out.memory)

private theorem raw (site : b.proc.code[pc]? = some (.step op y n)) (ok : scalar op) :
    Machine.advance q policy ⟨b.proc,pc,s⟩ b.stack memory = (runOp policy s memory op).map fun e =>
      .next ⟨b.proc,if e.ok then y else n,e.slots⟩ b.stack e.mem := by
  have normal : Optimization.ordinary (.step op y n) := by cases op <;> first | rfl | contradiction
  rw [Optimization.performed site normal]
  simp only [perform]
  cases runOp policy s memory op <;> rfl

private theorem walk_done : walk q cfg policy i n (some (.returned out held rs,w)) = some (.returned out held rs,w) := by
  unfold walk
  simp [Interleaving.Schedule.idle,Except.toOption]

private theorem runs (ready : Ready q names) (path : PlainStack q names b held)
    (seen : Visits names b.proc pc full) (count : Nat) :
    observe data (walk q cfg policy i count (state b pc s held rs w)) =
      (exec q policy count ⟨b.proc,pc,s⟩ b.stack w.memory).toOption := by
  induction count generalizing b pc full s i w rs held with
  | zero => rfl
  | succ count ih =>
    obtain ⟨_,site,valid⟩ := path.current pc full seen
    rw [walk_succ,exec]
    unfold Simple at valid
    split at valid
    · rename_i ok
      cases path <;> simp only [Context.call,Context.root] at site
      case root =>
        rw [ret_tick site,walk_done]
        simp [Context.root,Machine.advance,site,bind,Except.bind,pure,Except.pure,observe,data,report,Except.toOption]
      case push prev prior call _ status =>
        rw [resume_tick site,prev.supplied.rejoin]
        simp only [Except.toOption,Option.bind,prev.supplied.resumed]
        simp only [Context.call,Machine.advance,site,pure_bind]
        exact ih prev (prior.resumed call (status seen site))
    · rw [jump_tick site]
      simp only [Machine.advance,site,pure_bind]
      exact ih path (seen.next site (.head _))
    · rename_i name types args y n
      obtain ⟨target,got,ordinary,code,status⟩ := ready _ valid.1
      have cut := valid.2
      rw [got] at cut
      simp only [Option.any_some,decide_eq_true_eq] at cut
      rw [call_tick site got ordinary]
      simp only [cut,path.supplied.partition]
      have found : Machine.findProc q name = .ok target := by unfold Machine.findProc; rw [got]
      simp only [Machine.advance,site,prepare_empty,found,ordinary,Option.isSome_none,Bool.false_eq_true,if_false,
        bind,Except.bind,pure,Except.pure]
      exact ih (path.push seen site code status) .entry
    · rw [plain_tick site valid,raw site valid]
      cases h : runOp policy s w.memory _ with
      | error _ => rfl
      | ok e =>
        exact ih (w := {w with memory := e.mem}) path (seen.next site (runOp_successor h) (directScalar valid))
    · contradiction

theorem same_serial (c : Certificate p q root) (allowed : serial q c.methods c.after) :
    (Scheduler.execute q c.after args grants cfg policy fuel mem).toOption.map data =
      (exec q policy fuel (frame c.after args) [] mem).toOption := by
  rw [finished]
  obtain ⟨valid,links⟩ := c.ready allowed
  let start := privateBanks {protocols := grants.shared,memory := mem} (System.initial args.size).toArray c.after.decl.locals.length
  exact runs (w := start.2) (rs := start.1) (i := 0) (s := entrySlots c.after args)
    links (.root valid ⟨grants,rfl⟩) .entry fuel

end Vive.Compiler.Optimization.Banks
