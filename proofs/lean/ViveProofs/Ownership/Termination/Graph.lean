-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Steps
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination.Check
import Vive.Core.Reference.Refusal

/-!
# An acyclic supplier certificate

Within one activation the verifier traverses the successors
of each instruction from the entry. Results at shared joins
are cached. A call may descend to a previously normalized
activation or resume at its ordinary outcome. The proof
allows arbitrary native responses and every initial store.
-/
namespace ViveProofs.Ownership.Termination
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination (Names memo)

def edges (q : CheckedProc) (pc : Nat) := (q.code[pc]?.map Instr.successors).getD []

private theorem successors_call (name ts args ws y n) :
    Instr.successors (.step (.call name ts args ws) y n) = [y,n] := rfl

theorem Turn.present (step : Turn g q i s j t) : j ∈ edges q i := by
  cases step with
  | jump site => simp [edges,site,Instr.successors,Instr.edges]
  | op site ran =>
    rcases runOp_outcome ran with yes | both
    · simp [edges,site,Instr.successors,Instr.edges,yes]
    · rename_i out
      cases b : out.ok <;> simp [edges,site,Instr.successors,Instr.edges,both,b]
  | refused site _ => simp [edges,site,successors_call]
  | reply site _ _ =>
    rename_i bit pre got
    cases bit <;> simp [edges,site,successors_call]

def call? (q : CheckedProc) (i : Nat) : Option String :=
  match (q.code[i]? : Option Instr) with
  | some (.step (.call name ..) ..) => some name
  | _ => none

theorem Invokes.target (used : Invokes q i name) : call? q i = some name := by
  obtain ⟨_,_,_,_,_,site⟩ := used
  simp [call?,site]

def called (check : Names (Quiet g)) (q : CheckedProc) (pc : Nat) : Result (PLift (Children g q pc)) := do
  match known : call? q pc with
  | none => return ⟨fun _ used => by have := used.target; rw [known] at this; contradiction⟩
  | some name =>
    let ⟨ok⟩ ← check name
    return ⟨by intro n used; cases Option.some.inj (used.target.symm.trans known); exact ok⟩

def All (g : Checked) (q : CheckedProc) (ps : List Nat) := ∀ i ∈ ps, Stable g q i

theorem closure (names : Children g q pc) (sites : All g q (edges q pc)) : Stable g q pc :=
  fun _ => stops names (fun step => sites _ step.present _)

abbrev Cache (g : Checked) (q : CheckedProc) := Std.DHashMap Nat (fun i => PLift (Stable g q i))
abbrev Try (g : Checked) (q : CheckedProc) := StateT (Cache g q) Result
abbrev Sites (g : Checked) (q : CheckedProc) := (pc : Nat) → Try g q (PLift (Stable g q pc))

def each (site : Sites g q) : (ps : List Nat) → Try g q (PLift (All g q ps))
  | [] => pure ⟨by simp [All]⟩
  | pc :: more => do
    let ⟨next⟩ ← site pc
    let ⟨rest⟩ ← each site more
    return ⟨List.forall_mem_cons.mpr ⟨next,rest⟩⟩

def graph (names : Names (Quiet g)) (q : CheckedProc) : Nat → Sites g q
  | 0 => fun pc => throw s!"{q.decl.name}: possible cycle at PC {pc}"
  | d+1 => fun pc => do
    if let some ok := (← get).get? pc then return ok
    let ⟨calls⟩ ← called names q pc
    let ⟨steps⟩ ← each (graph names q d) (edges q pc)
    let ok := PLift.up (closure calls steps)
    modify (·.insert pc ok)
    return ok

abbrev Rule (g : Checked) := (names : Names (Quiet g)) → (q : CheckedProc) → Result (PLift (Stable g q 0))

def acyclic : Rule g := fun names q => (graph names q (q.code.size+1) 0).run' {}

def hierarchy (keys : List String) (rule : Rule g) : Nat → Names (Quiet g)
  | 0 => fun n => .error s!"{n}: possible recursive supply"
  | d+1 =>
    let lower := Thunk.mk fun _ => hierarchy keys rule d
    memo keys fun n => do
      match found : Machine.findProc g n with
      | .error _ => return ⟨by rintro _ _ _ _ _ _ ⟨_,hit,_⟩; simp [found] at hit⟩
      | .ok q =>
        if native : q.decl.nativeLeaf.isSome then
          return ⟨by
            rintro _ _ _ _ _ _ ⟨_,hit,local_,_⟩
            cases Except.ok.inj (hit.symm.trans found)
            rw [native] at local_
            contradiction⟩
        let ⟨ok⟩ ← rule (fun n => lower.get n) q
        return ⟨stable found ok⟩

def supplied (g : Checked) (rule : Rule g := acyclic) : Names (Quiet g) :=
  hierarchy (g.procs.map (·.decl.name)) rule (g.procs.length+1)

end ViveProofs.Ownership.Termination
