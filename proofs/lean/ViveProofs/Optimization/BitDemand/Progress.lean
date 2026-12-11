-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Invocations

/-! The raw point and call-exit inequalities justify each step of selected execution, including the original diagnostic at a fault or missing instruction. -/
namespace ViveProofs.Optimization.BitDemand
open Vive.Core

open Reference Vive.Core.BitDemand.Flow
variable {p : Checked} {t : Table} {root : String} {q : CheckedProc} {s v : Slots}
variable {ks ls : List Machine.Continuation}

theorem checked (c : Certificate p root r) (member : q ∈ p.procs) (hit : q.code[pc]? = some ins) :
    site r c.table q.decl.name ins pc :=
  c.covers q member (ins,pc) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hit))

theorem permitted (h : effects r t name pc (.step op y n)) : Permitted (point t name y) (r name pc) op := by
  intro dst l site
  unfold loadSite at site
  split at site <;> cases site <;> exact h

private theorem inputs (h : calls op = false) :
    required t name (.step op y n) = uses (point t name y) (point t name n) op := by
  have no : ∀ name types args, op ≠ .call name types args [] := by
    rintro _ _ _ rfl; cases h
  simp only [required,Points.required,point]

private theorem continued_eq (rel : Outputs (point t q.decl.name y) (point t q.decl.name n) a b)
    (mem : q ∈ p.procs) (stack : Stack p t root q.decl.name ks ls) :
    After p t root (continued q y n ks a) (continued q y n ls b) := by
  unfold continued
  rw [←rel.status,←rel.heap]
  have same := rel.slots
  cases h : a.ok <;> simp [h] at same <;> exact .next mem same stack

private theorem atom (mem : q ∈ p.procs) (stack : Stack p t root q.decl.name ks ls)
    (hit : q.code[pc]? = some (.step op y n)) (plain : calls op = false)
    (before : Aligned (required t q.decl.name (.step op y n)) s v)
    (choice : effects r t q.decl.name pc (.step op y n)) : Synchronized r t root p policy q pc s v ks ls m := by
  rw [inputs plain] at before
  have out := selectedOp (m := m) (policy := policy) (permitted choice) before
  unfold Synchronized
  rw [direct (f := ⟨q,pc,s⟩) hit plain]
  simp only [advance,hit,plain,Bool.false_eq_true,↓reduceIte]
  generalize runOp policy s m op = a, operation (r q.decl.name pc) policy v m op = b at *
  cases out with
  | error => exact .error
  | ok same => exact .ok (continued_eq same mem stack)

theorem step (c : Certificate p root r) (mem : q ∈ p.procs) (value : Aligned (point c.table q.decl.name pc) s v)
    (stack : Stack p c.table root q.decl.name ks ls) : Synchronized r c.table root p policy q pc s v ks ls m := by
  cases hit : q.code[pc]? with
  | none =>
    simp only [Synchronized,advance,Machine.advance,hit]
    exact .error
  | some ins =>
    obtain ⟨needs,extra⟩ := checked c mem hit
    have before := value.supported needs
    cases ins with
    | fault =>
      simp only [Synchronized,advance,Machine.advance,hit]
      refine .ok (.stop ?_)
      change Outcome _ (_,clean ks (releaseSlots s m)) (_,clean ls (releaseSlots v m))
      rw [value.releaseSlots,stack.clean]
      exact .fault
    | ret _ => exact leave hit before stack
    | jump k =>
      simp only [Synchronized,advance,Machine.advance,hit]
      exact .ok (.next mem before stack)
    | step op y n =>
      by_cases special : calls op
      · unfold calls at special
        split at special <;> try contradiction
        exact invoke mem hit before (fun ok => by cases ok; exact extra.2; exact extra.1) stack
      · exact atom mem stack hit (Bool.eq_false_iff.mpr special) before extra

theorem execution (c : Certificate p root r) (mem : q ∈ p.procs)
    (value : Aligned (point c.table q.decl.name pc) s v) (stack : Stack p c.table root q.decl.name ks ls) (fuel : Nat) :
    Together (Outcome (post c.table root))
      (Machine.exec p policy fuel ⟨q,pc,s⟩ ks m) (exec r p policy fuel ⟨q,pc,v⟩ ls m) := by
  induction fuel generalizing q pc s v ks ls m with
  | zero => exact .error
  | succ n ih =>
    refine (step c mem value stack).bind (fun _ _ paired => ?_)
    cases paired with
    | stop out => exact .ok out
    | next mem_ eq suspended => exact ih mem_ eq suspended

end ViveProofs.Optimization.BitDemand
