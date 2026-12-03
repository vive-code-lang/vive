-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Conditional.Source

/-! The formal slots of a procedure constrain its arguments
    independently. Their guards may activate at different times,
    including during the same traversal of the argument list. -/

namespace ViveProofs.Inference.Discovery.Conditional

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

open Traversal (sequence)

abbrev Pair := Expr × Formal

def pairs (args : Array Expr) (f : Signature) := args.toList.zip f.params.toList
def actual (a : Pair) := a.2.2.1

def Produces (lang : Language) (vars : Variables) (expr : Expr) (expected ref : Option Var) (cs : Clauses) :=
  ∀ {n old} (q : Snapshot old), Incoming n lang vars q → Allocated n expected → ∀ defer,
    Read n q (probe expr expected defer q) ref cs

def Operands (lang : Language) (vars : Variables) (ps : List Pair) (program : Nat → Clauses) (start : Nat) :=
  ∀ a ∈ ps.zipIdx start, Produces lang vars a.1.1 (some (actual a.1)) none (program a.2)

def clauses (ps : List Pair) (program : Nat → Clauses) (start : Nat := 0) :=
  (List.range' start ps.length).flatMap program

theorem holds_clauses (ps : List Pair) :
    Holds m (clauses ps program) ↔ ∀ i < ps.length, Holds m (program i) := by
  simp only [clauses,Holds,List.forall_mem_flatMap,List.mem_range'_1,Nat.zero_le,Nat.zero_add,true_and]

private theorem bound (p : HeaderSlots n f) (value : a ∈ pairs args f) : actual a < n := by
  obtain ⟨i,b,rfl⟩ := List.getElem_of_mem value
  unfold pairs at *
  rw [List.getElem_zip]
  exact p.2 _ (Array.mem_toList.mp (List.getElem_mem ..))

private theorem operands {q : Snapshot old} (ins : Incoming n lang vars q)
    (within : ∀ a ∈ xs, actual a < n) (law : Operands lang vars xs program start) :
    let z := (sequence (fun a => procArg a.1 a.2) xs q).2
    Step n q z (clauses xs program start) ∧ z.locals = q.locals := by
  induction xs generalizing q start with
  | nil => exact ⟨.skip ins.size ins.bounded,rfl⟩
  | cons pair xs ih =>
    have first := law (pair,start) (.head _) q ins (by simpa [Allocated] using within pair (.head _)) true
    obtain ⟨next,locals⟩ := ih (start := start + 1) (first.after ins) (fun a m => within a (.tail _ m)) (fun a m => law a (.tail _ m))
    exact ⟨first.toStep.then next,locals.trans first.locals⟩

theorem procedure (single : Unambiguous lang t) (head : Calls.Named lang.calls t (.procedure f))
    (args : Array Expr) (law : Operands lang vars (pairs args f) program 0) :
    Produces lang vars (.call t args) expected (some f.result)
      (clauses (pairs args f) program ++ [connects f.result expected]) := by
  intro n old q ins allowed defer
  rw [probe_procedure (ins.language.symm ▸ single) (ins.language.symm ▸ head),procArgs_sequence]
  have slots := ins.frame.headers _ _ head.2.2
  obtain ⟨asked,eq⟩ := ask_keeps ins.bounded expected
  obtain ⟨step,after⟩ := operands (ins.after asked.grows eq) (fun _ h => bound slots h) law
  have result := attach_step step.size step.growth.bounded slots.1 allowed
  have body := (Step.empty ins.size asked).then (step.then result.toStep)
  exact ⟨body,result.slot,result.result,result.locals.trans (after.trans eq)⟩

end ViveProofs.Inference.Discovery.Conditional
