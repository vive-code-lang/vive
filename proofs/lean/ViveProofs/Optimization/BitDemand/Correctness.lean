-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Progress
import Vive.Core.Optimize.BitDemand.Audit
import Vive.Compiler.Optimization.State

/-! A validated publication policy preserves all public slots and the complete memory for each instruction budget. Faults and diagnostics agree as well. -/
namespace ViveProofs.Optimization.BitDemand
open Vive.Core

open Reference Vive.Core.BitDemand.Flow
open Machine (Stop)
open Vive.Compiler.Optimization (observed)
variable {p : Checked} {r : Reads} {q : CheckedProc} {root : String}

theorem Aligned.formal (same : Aligned (public decl) s t) (live : i < decl.args.length) : s[i]! = t[i]! := by
  have cell := same.get i
  simp only [public,if_pos live] at cell
  exact cell.equal

theorem published (equal : Aligned (public decl) s t) :
    observed decl.args.length (.returned ok s) = observed decl.args.length (.returned ok t) := by
  simp only [observed,Option.some.injEq,Prod.mk.injEq,true_and]
  exact List.map_congr_left (fun _ h => equal.formal (List.mem_range.mp h))

def publication (q : CheckedProc) (res : Stop × Memory) := (observed q.decl.args.length res.1,res.2)

variable (c : Certificate p root r) (entry : p.procs.find? (·.decl.name == root) = some q)
variable (policy : RunPolicy) (args : Slots) (m : Memory)
include c entry

theorem runs (fuel : Nat) :
    Together (Outcome (fun _ => public q.decl))
      (Machine.exec p policy fuel (Machine.frame q args) [] m) (exec r p policy fuel (Machine.frame q args) [] m) := by
  have named : q.decl.name = root := by simpa using List.find?_some entry
  have member := List.mem_of_find?_eq_some entry
  subst root
  let path := execution (pc := 0) (s := entrySlots q args) (policy := policy) (m := m) c member .same .root fuel
  refine path.implies (fun _ _ out => ?_)
  cases out with
  | fault => exact .fault
  | returned eq => exact .returned (eq.supported (c.result q member rfl _))

theorem public_eq (fuel : Nat) :
    (Machine.exec p policy fuel (Machine.frame q args) [] m).map (publication q) =
      (exec r p policy fuel (Machine.frame q args) [] m).map (publication q) := by
  have both := runs c entry policy args m fuel
  generalize Machine.exec p policy fuel (Machine.frame q args) [] m = a,
    exec r p policy fuel (Machine.frame q args) [] m = b at *
  cases both with
  | error => rfl
  | ok eq =>
    cases eq with
    | fault => rfl
    | returned same => simp only [Except.map,publication,published same]

theorem result_iff (fuel : Nat) :
    (∃ stop, Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (stop,final) ∧
      observed q.decl.args.length stop = seen) ↔
    (∃ stop, exec r p policy fuel (Machine.frame q args) [] m = .ok (stop,final) ∧
      observed q.decl.args.length stop = seen) := by
  have bridge (a : Result (Stop × Memory)) :
      (∃ stop, a = .ok (stop,final) ∧ observed q.decl.args.length stop = seen) ↔
        a.map (publication q) = .ok (seen,final) := by
    cases a with
    | error => simp [Except.map]
    | ok pair =>
      obtain ⟨st,data⟩ := pair
      simp [Except.map,publication,and_comm]
      constructor
      · rintro ⟨_,⟨eq,rfl⟩,view⟩; exact ⟨eq,view⟩
      · exact fun h => ⟨st,⟨h.1,rfl⟩,h.2⟩
  rw [bridge,bridge,public_eq c entry]

end ViveProofs.Optimization.BitDemand
