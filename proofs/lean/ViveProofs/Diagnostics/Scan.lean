-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Transport

/-! Check one obligation at each fault pair reached by the translation
    validator. The paired PCs precede jump removal on one side and follow
    it on the other. An ordinary worker with no fault needs no traversal. -/
namespace ViveProofs.Diagnostics
open Vive.Core Reference Reference.Machine Vive.Compiler.Correspondence Vive.Analysis.Reachable

abbrev Inspect (test : SiteProperty) := ∀ a i b j, Result (PLift (test a i b j))

private def inspectList (p : α → Prop) (check : ∀ x, Result (PLift (p x))) :
    (xs : List α) → Result (PLift (∀ x ∈ xs, p x))
  | [] => .ok ⟨by simp⟩
  | x :: rest => do
    let head ← check x
    let tail ← inspectList p check rest
    return ⟨List.forall_mem_cons.mpr ⟨head.down,tail.down⟩⟩

private abbrev Obligation (test : SiteProperty) (a b : CheckedProc) (xy : Nat × Nat) :=
  a.code[xy.1]? = some .fault → test a xy.1 b (Alignment.head b xy.2)

private def inspectPair (read : Inspect test) (a b : CheckedProc) (xy : Nat × Nat) :
    Result (PLift (Obligation test a b xy)) := do
  if hit : a.code[xy.1]? = some .fault then
    let result ← read a xy.1 b (Alignment.head b xy.2)
    return ⟨fun _ => result.down⟩
  else return ⟨fun bad => (hit bad).elim⟩

private abbrev All (p q : Checked) (test : SiteProperty) (a : CheckedProc) :=
  ∀ b, q.findProc? a.decl.name = some b → ∀ i j, Alignment.Point p q a b i j → Obligation test a b (i,j)

/-- A scheduled worker can run under a parked parent. Cover its fault
    PC through a paired control-flow path in the translation. -/
def Paired (p q : Checked) (a : CheckedProc) (i : Nat) :=
  ∃ b j, q.findProc? a.decl.name = some b ∧ Alignment.Point p q a b i j

def Complete (p q : Checked) (a : CheckedProc) :=
  ∀ i : Nat, a.code[i]? = some .fault → Paired p q a i

private def cover (all : Bool) (a : CheckedProc) (pairs : List (Nat × Nat)) :
    Result (PLift (all → ∀ i : Nat, a.code[i]? = some .fault → ∃ j, (i,j) ∈ pairs)) := do
  if off : !all then return ⟨by simp_all⟩
  if found : ∀ i ∈ List.range a.code.size, a.code[i]? = some .fault → ∃ xy ∈ pairs, xy.1 = i then
    return ⟨by
      intro _ i hit
      obtain ⟨bound,_⟩ := Array.getElem?_eq_some_iff.mp hit
      obtain ⟨⟨_,j⟩,mem,rfl⟩ := found i (List.mem_range.mpr bound) hit
      exact ⟨j,mem⟩⟩
  throw s!"{a.decl.location}: unpaired fault in scheduled worker '{a.decl.name}'"

private def inspectWorker (p q : Checked) (read : Inspect test) (all : Bool) (a : CheckedProc) :
    Result (PLift (All p q test a ∧ (all → Complete p q a))) := do
  if safe : Instr.fault ∉ a.code then
    have no : ∀ i : Nat, a.code[i]? ≠ some .fault := fun _ hit => safe (Array.mem_of_getElem? hit)
    return ⟨⟨fun _ _ _ _ _ hit => (no _ hit).elim, fun _ _ hit => (no _ hit).elim⟩⟩
  match selected : q.findProc? a.decl.name with
  | none => throw s!"missing selected worker '{a.decl.name}'"
  | some b =>
    match eq : reachableFromRoots [(0,0)] (Alignment.edges p q a b) with
    | .error e => throw e
    | .ok pairs =>
      let sites ← inspectList _ (inspectPair read a b) pairs
      let covered ← cover all a pairs
      return ⟨by
        have exactPair := (reachableFromRoots_exact eq).2.1
        constructor
        · intro target found i j reached
          cases Option.some.inj (selected.symm.trans found)
          exact sites.down _ ((exactPair _).mpr reached)
        · intro required i hit
          obtain ⟨j,mem⟩ := covered.down required i hit
          exact ⟨b,j,selected,(exactPair _).mp mem⟩⟩

structure Claims (p q : Checked) (test : SiteProperty) (all : Bool) : Prop where
  aligned : ForFaults p q test
  complete : all → ∀ a, p.findProc? a.decl.name = some a → Complete p q a

def inspect (p q : Checked) (read : Inspect test) (all : Bool) : Result (PLift (Claims p q test all)) := do
  let table ← inspectList _ (inspectWorker p q read all) p.procs
  return ⟨by
    constructor
    · intro name a b i j left right
      rw [←proc_name left] at right
      rw [Checked.findProc?_eq] at left
      exact (table.down _ (List.mem_of_find?_eq_some left)).1 b right i j
    · intro required a found
      rw [Checked.findProc?_eq] at found
      exact (table.down _ (List.mem_of_find?_eq_some found)).2 required⟩

def inspectFaults (p q : Checked) (read : Inspect test) : Result (PLift (ForFaults p q test)) := do
  let checked ← inspect p q read false
  return ⟨checked.down.aligned⟩

end ViveProofs.Diagnostics
