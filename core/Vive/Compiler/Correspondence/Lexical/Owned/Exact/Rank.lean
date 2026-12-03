-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Exhaustion

/-!
# Progress up to the next observable action

A call, explicit resource release, or return ends the search. The
rank decreases on every intervening edge. A proposal is checked
against the actual instructions. The rejection edge of an exhaustive
tag test is infeasible when all its other tags have been excluded.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core

def silent (q : CheckedProc) : Op → Bool
  | .call .. | .host (.textEq ..) => false
  | op => (Marked.releaseAt q op).isNone

def edges (g : Checked) (q : CheckedProc) (pc : Nat) : Instr → List Nat
  | .jump dst => [dst]
  | .step op y n => if silent q op then (if n = pc ∧ exhaustive g q pc op then [y] else [y,n]) else []
  | _ => []

structure Rank (g : Checked) (q : CheckedProc) where
  level : Nat → Nat
  descends : ∀ {pc : Nat} {instr}, q.code[pc]? = some instr → ∀ next ∈ edges g q pc instr, level next < level pc

theorem Rank.jump (r : Rank g q) {pc : Nat} (hit : q.code[pc]? = some (.jump target)) :
    r.level target < r.level pc := r.descends hit _ (List.mem_cons_self ..)

theorem Rank.step {ctx : Session g σ} (r : Rank g q) (past : Running ctx q args pc s m h prior)
    (hit : q.code[pc]? = some (.step op y n)) (quiet : silent q op) (ran : Reference.runOp ctx.policy s m op = .ok out) :
    r.level (if out.ok then y else n) < r.level pc := by
  apply r.descends hit
  simp only [edges,quiet,↓reduceIte]
  by_cases last : n = pc ∧ exhaustive g q pc op
  · simp [last,exhaustive_passes past last.2 ran]
  · cases out.ok <;> simp [last]

private def visit (next : Array (List Nat)) : Nat → Array Nat → Nat → Array Nat
  | 0, rs, _ => rs
  | fuel+1, rs, i =>
    if rs[i]?.getD 1 != 0 then rs
    else
      let steps := next[i]!
      let ranks := steps.foldl (visit next fuel) (rs.set! i 1)
      let level := steps.foldl (fun best j => max best (ranks[j]?.getD 0)) 0
      ranks.set! i (level+1)

def rank (g : Checked) (q : CheckedProc) : Result (Rank g q) :=
  let count := q.code.size
  let indices := List.range count
  let next := (Array.range count).map fun i => edges g q i q.code[i]!
  let levels := indices.foldl (visit next count) (Array.replicate count 0)
  let level := fun i : Nat => levels[i]?.getD 0
  if checked : indices.all (fun i => next[i]!.all (fun j => level j < level i)) then
    .ok ⟨level,by
      intro pc instr hit dst listed
      obtain ⟨inside,get⟩ := Array.getElem?_eq_some_iff.mp hit
      have seen := List.all_eq_true.mp checked pc (List.mem_range.mpr inside)
      have row : next[pc]! = edges g q pc instr := by
        rw [getElem!_pos next pc (by simp [next,count,inside])]
        simp [next,get,getElem!_pos q.code pc inside]
      change next[pc]!.all _ = true at seen
      rw [row] at seen
      exact of_decide_eq_true (List.all_eq_true.mp seen _ listed)⟩
  else .error "potential silent cycle before the next lexical action"

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
