-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Operands

/-! The production checker stores the names of procedures without an
    ordinary refusal in a hash set. The typing rule consults the named
    declaration and its exact bindings. -/

namespace ViveProofs.Typing

open Vive.Core Vive.Core.Typing

private def collect (quiet : Std.HashSet String) (q : CheckedProc) :=
  if q.decl.fixedExit q.code then quiet.insert q.decl.name else quiet

private theorem collect_eq (qs : List CheckedProc) (quiet : Std.HashSet String)
    (names : (qs.map (·.decl.name)).Nodup) (n : String) :
    (qs.foldl collect quiet).contains n =
      (quiet.contains n || (qs.find? (·.decl.name == n)).any (fun q => q.decl.fixedExit q.code)) := by
  induction qs generalizing quiet with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp names
    rw [List.foldl_cons, ih _ rest]
    by_cases hit : q.decl.name = n
    · subst n
      have noneAfter : qs.find? (·.decl.name == q.decl.name) = none := by
        apply List.find?_eq_none.mpr
        intro t mem
        simp only [beq_iff_eq]
        exact fun e => fresh (List.mem_map.mpr ⟨t, mem, e⟩)
      cases fixed : q.decl.fixedExit q.code <;> simp [noneAfter, collect, fixed]
    · cases fixed : q.decl.fixedExit q.code <;> simp [collect, beq_eq_false_iff_ne.mpr hit, fixed]

private def applyBinding (quiet current : Std.HashSet String) (pair : String × ProcedureBindings) :=
  if pair.2.fixedExits quiet.contains then current else current.erase pair.1

private theorem bindings_eq (bs : MethodTable) (quiet current : Std.HashSet String)
    (distinct : (bs.map Prod.fst).Nodup) (n : String) :
    (bs.foldl (applyBinding quiet) current).contains n =
      (current.contains n && (bs.lookup n).all (·.fixedExits quiet.contains)) := by
  induction bs generalizing current with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨m, b⟩ := x
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    rw [List.foldl_cons, ih _ rest]
    by_cases hit : n = m
    · subst n
      have noneAfter : xs.lookup m = none := by
        apply List.lookup_eq_none_iff.mpr
        intro x hx
        simp only [bne_iff_ne]
        exact fun eq => fresh (List.mem_map.mpr ⟨x, hx, eq.symm⟩)
      cases ok : b.fixedExits quiet.contains <;> simp [noneAfter, applyBinding, ok]
    · cases ok : b.fixedExits quiet.contains <;> simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hit, beq_eq_false_iff_ne.mpr (Ne.symm hit), applyBinding, ok]

/-- Distinct names and binding groups make the production set of
    refusal-free calls exactly the function in the typing environment. -/
theorem withoutErr_eq (names : (p.procs.map (·.decl.name)).Nodup) (bindings : (p.methods.map Prod.fst).Nodup) :
    p.withoutErr.contains = (env p d plan).withoutErr := by
  let quiet := p.procs.foldl collect {}
  have same : quiet.contains = fun n => (p.findProc? n).any (fun q => q.decl.fixedExit q.code) := by
    funext n
    simpa [quiet, Checked.findProc?_eq] using collect_eq p.procs {} names n
  funext n
  change (p.methods.foldl (applyBinding quiet) quiet).contains n = _
  rw [bindings_eq _ _ _ bindings, same]
  rfl

end ViveProofs.Typing
