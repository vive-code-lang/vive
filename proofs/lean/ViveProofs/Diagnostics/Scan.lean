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

private def inspectWorker (p q : Checked) (read : Inspect test) (a : CheckedProc) :
    Result (PLift (All p q test a)) := do
  if safe : Instr.fault ∉ a.code then
    return ⟨fun _ _ _ _ _ hit => (safe (Array.mem_of_getElem? hit)).elim⟩
  match selected : q.findProc? a.decl.name with
  | none => throw s!"missing selected worker '{a.decl.name}'"
  | some b =>
    match eq : reachableFromRoots [(0,0)] (Alignment.edges p q a b) with
    | .error e => throw e
    | .ok pairs =>
      let sites ← inspectList _ (inspectPair read a b) pairs
      return ⟨by
        intro target found i j reached
        cases Option.some.inj (selected.symm.trans found)
        exact sites.down _ (((reachableFromRoots_exact eq).2.1 _).mpr reached)⟩

def inspectFaults (p q : Checked) (read : Inspect test) : Result (PLift (ForFaults p q test)) := do
  let table ← inspectList _ (inspectWorker p q read) p.procs
  return ⟨by
    intro name a b i j left right
    rw [←proc_name left] at right
    rw [Checked.findProc?_eq] at left
    exact table.down _ (List.mem_of_find?_eq_some left) b right i j⟩

end ViveProofs.Diagnostics
