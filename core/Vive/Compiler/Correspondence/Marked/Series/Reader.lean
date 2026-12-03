-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Series.Run

/-! A repeated outer dispatch proposes the next piece's program
point. Its argument setup belongs to that piece. The validator checks
every feasible path to the proposed join before using the next proof. -/
namespace Vive.Compiler.Correspondence.Marked.Series
open Core Reference Body
variable {policy : RunPolicy}

private def setup (q : CheckedProc) (args : List Nat) : Nat → Nat
  | 0 => 0
  | pc+1 =>
    match q.code[pc]? with
    | some (.step (.set dst _) y _) => if y == pc+1 && args.contains dst then setup q args pc else pc+1
    | _ => pc+1

def joins (q : CheckedProc) (name : String) :=
  (q.code.toList.zipIdx.filterMap fun (op,pc) => match op with
    | .step (.call n _ xs _) .. => if n == name then some (setup q xs pc) else none
    | _ => none).drop 1

private def check (scope : Scope) (q : CheckedProc) (pc : Nat) (places : List Nat) :
    (ps : List Procedure) → Result (PLift (CheckedPieces scope q pc ps))
  | [] => throw "missing final match"
  | [body] => do
    let final ← checkPhase scope q pc [] none (body.script.protocol body.ports 0)
    return ⟨.last final.down⟩
  | body :: next :: rest => do
    let dest :: later := places | throw "missing next dispatch"
    let part ← checkPhase scope q pc [] (some (.recurrent dest {})) (body.script.protocol body.ports 0)
    let tail ← check scope q dest later (next :: rest)
    return ⟨.link part.down tail.down⟩

structure Certificate (c : Expression.Source) (q : CheckedProc) (scope : Scope) where
  plan : List Procedure
  parsed : Series.read c scope.records = .ok plan
  checked : CheckedPieces scope q 0 plan

def certify (c : Expression.Source) (q : CheckedProc) (scope : Scope) : Result (Certificate c q scope) := do
  let some op := candidate c | throw "requires consecutive matches on the same operation"
  let (target,_,_) ← provider c op
  match parsed : Series.read c scope.records with
  | .error why => throw why
  | .ok plan =>
    let checked ← check scope q 0 (joins q target) plan
    return ⟨plan,parsed,checked.down⟩

theorem Certificate.performs (cert : Certificate c q scope) (arity : args.size = q.decl.args.length)
    (run : Observes p policy oracle q 0 (entrySlots q args) m h calls point n k) (included : scope.Includes p) :
    Performs point cert.plan (entrySlots q args) calls :=
  cert.checked.performs included (by simp [entrySlots,Proc.slots,arity]) run

theorem Certificate.execution (cert : Certificate c q scope) (arity : args.size = q.decl.args.length)
    (run : Provider.Execution p policy oracle (Machine.frame q args) [] m h (.returned ok out) n k)
    (included : scope.Includes p) :
    ∃ calls, History p policy oracle q 0 (entrySlots q args) m h calls ok out n k ∧
      Performs (.returned ok out) cert.plan (entrySlots q args) calls := by
  obtain ⟨_,seen⟩ := History.ofExecution run
  exact ⟨_,seen,cert.performs arity seen included⟩

end Vive.Compiler.Correspondence.Marked.Series
