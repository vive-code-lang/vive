-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Ticks
import Vive.Compiler.Optimization.Local

/-! When the last scheduling instruction disappears, the ordinary
caller dispatches to the serial interpreter. Every reached tick of
the resulting simple worker gives the same slot and memory outcome. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving (hit)
variable {p q : Checked} {a b : CheckedProc} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {s : Slots} {w : World}
variable {pc i j y n k d : Nat} {held : Standard.Local} {ls rs : Rows} {flag : Bool} {x : Arg}
variable {full : Mask}
open Machine

def data (out : Scheduler.Outcome) := (out.stop,out.memory)

def simple : Instr → Bool
  | .ret _ | .jump _ => true
  | .step op .. => scalar op
  | _ => false

def serial (proc : CheckedProc) := proc.code.all simple

private theorem simple_at (ok : serial b) (site : b.code[pc]? = some instr) : simple instr :=
  by obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp site; exact Array.all_eq_true.mp ok _ bound

private theorem raw (site : b.code[pc]? = some (.step op y n)) (ok : scalar op) :
    Machine.advance q policy ⟨b,pc,s⟩ [] memory = (runOp policy s memory op).map fun e =>
      .next ⟨b,if e.ok then y else n,e.slots⟩ [] e.mem := by
  have normal : Optimization.ordinary (.step op y n) := by cases op <;> first | rfl | contradiction
  rw [Optimization.performed site normal]
  simp only [perform]
  cases runOp policy s memory op <;> rfl

private theorem walk_done : walk q cfg policy i n (some (.returned out held rs,w)) = some (.returned out held rs,w) := by
  unfold walk
  simp [Interleaving.Schedule.idle,Except.toOption]

private theorem runs (accepted_ : Body a b) (allowed : serial b) (seen : Visits b pc full) (count : Nat) :
    observe data (walk q cfg policy i count (state b pc s held rs w)) =
      (exec q policy count ⟨b,pc,s⟩ [] w.memory).toOption := by
  induction count generalizing pc full s i w rs with
  | zero => rfl
  | succ count ih =>
    obtain ⟨_,op,_,site,_⟩ := accepted (accepted_.all pc full seen)
    have plain := simple_at allowed site
    rw [walk_succ,exec]
    cases op with
    | fault => contradiction
    | ret ok =>
      rw [ret_tick site,walk_done]
      simp [Machine.advance,site,bind,Except.bind,pure,Except.pure,observe,data,report,Except.toOption]
    | jump y =>
      rw [jump_tick site]
      simp only [Machine.advance,site,pure_bind]
      exact ih (seen.next site (.head _))
    | step op y n =>
      rw [plain_tick site plain,raw site plain]
      cases h : runOp policy s w.memory op with
      | error _ => rfl
      | ok e =>
        have next := seen.next site (runOp_successor h)
        exact ih (w := {w with memory := e.mem}) next

theorem same_serial (accepted_ : Body a b) (allowed : serial b) :
    (Scheduler.execute q b args grants cfg policy fuel mem).toOption.map data =
      (exec q policy fuel (frame b args) [] mem).toOption := by
  rw [finished]
  let start := privateBanks {protocols := grants.shared,memory := mem} (System.initial args.size).toArray b.decl.locals.length
  exact runs (w := start.2) (rs := start.1) (i := 0) (held := grants.initial 17) (s := entrySlots b args)
    accepted_ allowed .entry fuel

end Vive.Compiler.Optimization.Banks
