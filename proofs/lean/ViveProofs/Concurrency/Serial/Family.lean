-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Calls

/-! A serial worker invocation stays in its transitive call graph
    until it gives its result back to the caller. Only these callees
    need to exclude explicit faults while a sibling is outstanding. -/
namespace ViveProofs.Concurrency.Serial
open Vive.Core Reference Machine
open Interference (Member bodies part eachGate)

def Within (P : CheckedProc → Prop) (f : Frame) (stack : List Continuation) :=
  P f.proc ∧ ∀ k ∈ stack, P k.caller.proc

def Closed (p : Checked) (P : CheckedProc → Prop) :=
  ∀ {q : CheckedProc} {pc : Nat} {name ts args ws y n target}, P q →
    q.code[pc]? = some (.step (.call name ts args ws) y n) → findProc p name = .ok target → P target

private def ordinaryExit : Instr → Bool
  | .fault => false
  | _ => true

def Within.after (P : CheckedProc → Prop) : Next → Prop
  | .next f stack _ => Within P f stack
  | .stop (.returned ..) _ => True
  | .stop (.fault _) _ => ∃ q, P q ∧ ¬q.code.all ordinaryExit

theorem Within.follow {f : Frame} (before : Within P f stack) (closed : Closed p P) (ran : advance p policy f stack m = .ok out) :
    Within.after P out := by
  cases InstructionStep.observed ran with
  | fault site =>
    refine ⟨f.proc,before.1,fun all => ?_⟩
    obtain ⟨i,atPC⟩ := Array.getElem?_eq_some_iff.mp site
    have test := Array.all_eq_true.mp all _ i
    rw [atPC] at test
    contradiction
  | jump | refused | op => exact before
  | call site _ found _ =>
    refine ⟨closed before.1 site (by simp [findProc,Checked.findProc?_eq,found,pure,Except.pure,frame]),?_⟩
    intro k member
    rcases List.mem_cons.mp member with rfl | member
    · exact before.1
    · exact before.2 _ member
  | ret =>
    cases stack with
    | nil => trivial
    | cons k rest => exact ⟨before.2 k List.mem_cons_self,fun i h => before.2 i (List.mem_cons_of_mem k h)⟩

def Known (p : Checked) := Within (· ∈ p.procs)

theorem Known.next (before : Known p f stack) (ran : advance p policy f stack m = .ok (.next g ks z)) : Known p g ks :=
  Within.follow before (fun _ _ found => List.mem_of_find?_eq_some (Interleaving.procedure found)) ran

theorem Known.entry (found : findProc p name = .ok q) : Known p (frame q args) [] :=
  ⟨List.mem_of_find?_eq_some (Interleaving.procedure found),by simp⟩

def Quiet (p : Checked) (name : String) := ∀ q, Member p name q → q.code.all ordinaryExit
private def check (p : Checked) (name : String) := (bodies p name).toOption.any (part · ordinaryExit)

private theorem checked (h : check p name) : Quiet p name := by
  intro q member
  cases eq : bodies p name <;> simp only [check,eq,Except.toOption,Option.any] at h
  · contradiction
  · exact List.all_eq_true.mp h q (member.included eq)

def guarded (p : Checked) :=
  part p.procs ordinaryExit || eachGate p fun site => check p site.left.name && check p site.right.name

theorem guarded.workers (g : guarded p) (member : parent ∈ p.procs) (site : Parallel.site parent pc = .ok s) :
    Quiet p s.left.name ∧ Quiet p s.right.name := by
  rcases Bool.or_eq_true_iff.mp g with all | arms
  · have every : ∀ name, Quiet p name := by
      rintro _ q ⟨_,_,found⟩
      exact List.all_eq_true.mp all q (List.mem_of_find?_eq_some (Interleaving.procedure found))
    exact ⟨every _,every _⟩
  · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp (eachGate.member arms member site)
    exact ⟨checked left,checked right⟩

end ViveProofs.Concurrency.Serial
