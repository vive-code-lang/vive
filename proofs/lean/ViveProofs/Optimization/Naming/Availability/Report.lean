-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Availability.Declarations
import ViveProofs.Optimization.Naming.Availability.Labels

/-! The selected call definition records the last formal at that actual on each exit. -/
namespace ViveProofs.Optimization.Naming.Availability
open Vive.Core SSA SSA.Builder
open Vive.Core.Typing
namespace Calls

def Shared (q : Proc) := ∀ s ∈ q.args, s.sharedReferenceInput → ∀ g args i ok, capture g q args i s ok = none

theorem shared (h : Retained q) : Shared q := by
  intro s mem yes g args i ok
  unfold Slot.sharedReferenceInput at yes
  obtain ⟨both,ref_⟩ := Bool.and_eq_true_iff.mp yes
  have roots := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp both).2
  rw [h.capture mem roots]
  split at ref_ <;> first | contradiction | (rename_i t eq; rw [eq]; rfl)

structure Report (pc : Nat) (q : Proc) (args : List Nat) (ok : Bool)
    (old dst : Frame) (writes : List (Nat × Definition)) : Prop where
  width : dst.size = old.size
  items : ∀ i d, (i,d) ∈ writes → ∃ s, (i,s) ∈ args.zip q.args ∧ d = .value (key pc i ok (q.liveOnExit ok s))
  absent : ∀ i, writes.lookup i = some (.value .vacant) → mark dst i = false
  idle : ∀ i, writes.lookup i = none → mark dst i = mark old i

private theorem Report.start : Report pc q args ok f f [] := ⟨rfl,by simp,by simp,by simp⟩

private theorem width (g : Env) (q : Proc) (args ok) (f : Frame) (x) :
    (captureStep g q args ok f x).size = f.size := by
  unfold captureStep
  cases capture g q args x.1 x.2 ok <;> simp

private theorem other (h : j ≠ i) : mark (captureStep g q args ok f (i,s)) j = mark f j := by
  unfold captureStep
  cases capture g q args i s ok <;> simp [mark,getElem!_def,Ne.symm h]

private theorem clear (h : q.liveOnExit ok s = false) (inside : i < f.size) :
    mark (captureStep g q args ok f (i,s)) i = false := by simp [captureStep,capture,h,mark,getElem!_def,inside,occupied]

variable {old dst : Frame}

private theorem Report.push (h : Report pc q args ok old dst ws) (mem : (i,s) ∈ args.zip q.args)
    (inside : i < old.size) : Report pc q args ok old (captureStep g q args ok dst (i,s))
    ((i,.value (key pc i ok (q.liveOnExit ok s)))::ws) := by
  refine ⟨(Calls.width ..).trans h.width,?_,?_,?_⟩
  · intro j d hit
    rcases List.mem_cons.mp hit with same | tail
    · cases same; exact ⟨s,mem,rfl⟩
    exact h.items j d tail
  · intro j lookup_
    by_cases eq : j = i
    · subst j
      have missing : q.liveOnExit ok s = false := by simpa [key] using lookup_
      exact clear missing (h.width ▸ inside)
    rw [other eq]
    apply h.absent
    simpa only [List.lookup,show (j == i) = false by simpa using eq] using lookup_
  intro j lookup_
  by_cases eq : j = i
  · simp [eq] at lookup_
  rw [other eq]
  exact h.idle _ (by simpa only [List.lookup,show (j == i) = false by simpa using eq] using lookup_)

private theorem offered (h : Report pc q args ok old dst (Naming.changes e (side ok))) (law : Shared q)
    (mem : (i,s) ∈ args.zip q.args) (inside : i < old.size) :
    Report pc q args ok old (captureStep g q args ok dst (i,s)) (Naming.changes (formal pc q e (i,s)) (side ok)) := by
  rw [entries]
  split
  · rename_i yes
    rw [captureStep,law s (List.of_mem_zip mem).2 yes g args i ok]
    exact h
  exact h.push mem inside

private theorem supplied {ps : List (Nat × Slot)} (h : Report pc q args ok old dst (Naming.changes e (side ok)))
    (all : ps ⊆ args.zip q.args) (law : Shared q) (inside : ∀ i ∈ args, i < old.size) :
    Report pc q args ok old (ps.foldl (captureStep g q args ok) dst) (Naming.changes (ps.foldl (formal pc q) e) (side ok)) := by
  induction ps generalizing dst e with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨i,s⟩ := x
    have mem := all List.mem_cons_self
    rw [List.foldl_cons,List.foldl_cons]
    exact ih (offered h law mem (inside _ (List.of_mem_zip mem).1)) (fun _ mem => all (.tail _ mem))

private theorem unaffected (ws : List CallWindow) (e : SiteEffects) :
    Naming.changes (ws.foldl window e) exit = Naming.changes e exit := by
  induction ws generalizing e with
  | nil => rfl
  | cons w ws ih => rw [List.foldl_cons,ih,unchanged]

theorem report (types : calls.get! name = signature q) (arity : args.length = q.args.length)
    (law : Retained q) (inside : ∀ i ∈ args, i < f.size) :
    Report pc q args ok f (callFrame g f q args ok)
      (Naming.changes (footprint deferred pc (.step (.call name ts args ws) y n) rets clean calls (fun _ => [])) (side ok)) := by
  rw [formula types arity,unaffected,callFrame_eq]
  apply supplied _ (fun _ => id) (shared law) inside
  cases ok <;> exact Report.start

end Calls

end ViveProofs.Optimization.Naming.Availability
