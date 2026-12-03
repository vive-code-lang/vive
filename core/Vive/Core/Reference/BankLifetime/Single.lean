-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Operations
import Vive.Core.Reference.BankLifetime.Initial
import Vive.Core.Reference.Interleaving.Execute

namespace Vive.Core.Reference.BankLifetime
namespace Single
open Scheduler (Activation World Task)
open Interleaving (hit)
open Interleaving.Schedule (run bounds)

def supports (q : CheckedProc) (width : Nat) (ins : Instr) : Bool :=
  bounds q.code.size ins && match ins with
    | .step op .. => direct q.decl width op
    | _ => true

def Body (q : CheckedProc) (width : Nat) : Prop :=
  q.code.size > 0 ∧ ∀ pc : Fin q.code.size, supports q width q.code[pc.val] = true

instance (q width) : Decidable (Body q width) := by unfold Body; infer_instance

structure Here (a : Activation) : Prop where
  code : Body a.frame.proc a.banks.size
  pc : a.frame.pc < a.frame.proc.code.size
  stack : a.stack = []

inductive Progress (a : Activation) : Task → Prop
  | active (here : Here b) (identity : Later a b) : Progress a (.active b)
  | done (identity : Evolution a.frame.slots a.banks slots banks) : Progress a (.returned (.returned ok slots) held banks)
  | fault : Progress a (.returned (.fault message) held banks)

variable {a b : Activation} {t : Task} {w z : World} {q : CheckedProc}

private theorem next (ok : Here a) (step : Scheduler.active p cfg policy a w = .ok (t,z)) :
    Progress a t := by
  have found := getElem?_pos a.frame.proc.code a.frame.pc ok.pc
  have form := ok.code.2 ⟨_,ok.pc⟩
  cases ins : a.frame.proc.code[a.frame.pc]'ok.pc <;> simp only [ins] at form found
  case step op y n =>
    simp only [supports,bounds,Bool.and_eq_true,decide_eq_true_eq] at form
    cases step_direct form.2 found step with
    | wait => exact .active ok (.same _ _)
    | next branch proc stack _ width _ evolve =>
      refine .active ⟨by rw [proc,width]; exact ok.code,?_,stack.trans ok.stack⟩ evolve
      rw [proc]
      rcases branch with go|go <;> rw [go]
      · exact form.1.1
      · exact form.1.2
  all_goals
    simp [Scheduler.active,Scheduler.advanceFrame,hit found,Machine.advance,found,ok.stack,
      bind,Except.bind,pure,Except.pure] at step
    obtain ⟨rfl,rfl⟩ := step
  case ret => exact .done (.same _ _)
  case fault => exact .fault
  case jump pc =>
    have bound : pc < a.frame.proc.code.size := by simpa [supports,bounds] using form
    exact .active ⟨ok.code,bound,rfl⟩ (.same _ _)

private theorem Progress.before (h : Progress b t) (prior : Later a b) : Progress a t := by
  cases h with
  | active here identity => exact .active here (prior.trans identity)
  | done identity => exact .done (prior.trans identity)
  | fault => exact .fault

theorem Progress.step (ok : Progress a t) (ran : Scheduler.step p cfg policy tick w t = .ok (u,z)) :
    Progress a u := by
  cases ok with
  | done same => cases ran; exact .done same
  | fault => cases ran; exact .fault
  | active now old => exact (next now ran).before old

theorem Progress.run (ok : Progress a t) (ran : run p cfg policy t w ticks = .ok (u,z)) : Progress a u := by
  induction ticks generalizing t w with
  | nil => cases ran; exact ok
  | cons _ _ ih =>
    obtain ⟨⟨_,_⟩,acted,more⟩ := Result.bind_ok ran
    exact ih (ok.step acted) more

theorem Here.prefix (ok : Here a) (ran : run p cfg policy (.active a) w ticks = .ok (.active b,z)) :
    Here b ∧ Later a b := by
  cases (Progress.active ok (.same _ _)).run ran with
  | active here since => exact ⟨here,since⟩

structure Prefix (a : Activation) : Prop where
  here : Here a
  valid : Valid a

theorem Prefix.run (old : Prefix a) (ran : run p cfg policy (.active a) w ticks = .ok (.active b,z)) :
    Prefix b ∧ Later a b :=
  let ⟨valid,since⟩ := old.here.prefix ran
  ⟨⟨valid,since.valid old.valid⟩,since⟩

def Program (q : CheckedProc) := Body q q.decl.slots.length
instance (q) : Decidable (Program q) := by unfold Program; infer_instance

theorem Program.start (law : Program q) (arity : args.size = q.decl.args.length)
    (size : args.size ≤ base.nextBank) (ready : Ready args) : Prefix (start base q args grants) := by
  refine ⟨⟨?_,law.1,rfl⟩,initial_valid size ready⟩
  simpa [Program,width,arity,Proc.slots,start,Scheduler.privateBanks,System.initial,Machine.frame] using law

theorem Program.prefix (law : Program q) (arity : args.size = q.decl.args.length)
    (size : args.size ≤ base.nextBank) (ready : Ready args)
    (ran : run p cfg policy (.active (BankLifetime.start base q args grants)) w ticks = .ok (.active b,z)) :
    Prefix b := ((law.start arity size ready).run ran).1

theorem Prefix.identity {id : Nat} (pre : Prefix a) (old : Locates key realm a i id xs)
    (ran : Interleaving.Schedule.run p cfg policy (.active a) w ticks = .ok (.active b,z))
    (now : Locates key realm b j token ys) : token = id ∧ xs.size ≤ ys.size :=
  (pre.run ran).2.identity pre.valid old now

/-- After close, every successful continuation rejects the locator in
    every bank, allowing arbitrary control flow and further allocations. -/
theorem Prefix.release (pre : Prefix a) (old : Locates key realm a i token xs)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.drop i) y n)) :
    ∃ b z, Scheduler.active p cfg policy a w = .ok (.active b,z) ∧
      z.memory.released = w.memory.released.push token ∧
      ∀ cfg' policy' ticks c final, Interleaving.Schedule.run p cfg' policy' (.active b) z ticks = .ok (.active c,final) →
        ∀ j, has key realm c j = false := by
  obtain ⟨b,z,did,_,receipt⟩ := old.drop (p := p) (cfg := cfg) (policy := policy) (w := w) site
  cases next pre.here did with
  | active here flow =>
    refine ⟨b,z,did,receipt.receipt,?_⟩
    intro _ _ _ _ _ ran j
    exact (here.prefix ran).2.retired (flow.names pre.valid.names)
      (receipt.cursor (pre.valid.past old)) receipt.vacant j

end Single

end Vive.Core.Reference.BankLifetime
