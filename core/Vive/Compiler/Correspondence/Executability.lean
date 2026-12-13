-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Alignment.Decline
import Vive.Compiler.Correspondence.Alignment.Visited
import Vive.Compiler.Correspondence.Meaning
import Vive.Core.Reference.Typing.Code

/-! Use the selection's backward alignment to recover the specialized
    instruction at a visited site of the actual graph. When selection
    requested library workers, the premise concerns their isolated
    checked definitions. -/
namespace Vive.Compiler.Correspondence.Selection
open Core Reference

def ResolvedProgram (p : Checked) : Prop := ∀ q ∈ p.procs, Instructions q.code

structure Executable (p : Checked) (root : String) (notes : Typing.Notes) : Prop where
  visit : ∀ {q pc op y z}, Typed.Visited p root notes q pc → q.code[pc]? = some (.step op y z) → Specialized op

theorem Executable.instantiated (h : Executable p root n) : Typed.Instantiated p root n :=
  fun visited fetch => h.visit visited fetch

theorem Specialized.keyless (h : Specialized op) : KeyLower.keyOperand? (.step op y z) = none := by
  cases op <;> first | rfl | contradiction

theorem Specialized.closed_integer (h : Specialized op) : Typed.ClosedInteger op := by
  cases op <;> first | trivial | contradiction

theorem Executable.sequential (h : Executable p root n) (typed : Typing.WellTyped p root n)
    (ordinary : Typed.Unscheduled p) : Typed.Sequential p root n :=
  fun visit site => Typed.unscheduled_op ordinary (Typing.reachable_typed typed visit.reached).1 site
    (h.visit visit site).keyless (h.visit visit site).closed_integer

theorem Executable.aligned (cert : Alignment.Certificate p q root) (library : ResolvedProgram q)
    (typed : Typing.WellTyped p root n) : Executable p root n := by
  constructor
  intro a pc op y z visit site
  obtain ⟨_,_,b,_,_,found,pair⟩ := cert.visited typed visit
  obtain ⟨_,_,hit,_⟩ := pair.step site
  rw [Checked.findProc?_eq] at found
  exact library b (List.mem_of_find?_eq_some found) _ (Array.mem_toList.mpr (Array.mem_of_getElem? hit))

theorem Executable.direct (mono : Typed.Monomorphic p) (clean : Typed.NoKeys p)
    (typed : Typing.WellTyped p root n) : Executable p root n := by
  constructor
  intro q pc op y z visited site
  have hold := clean _ (Typing.reachable_typed typed visited.reached).1 _ _ site
  have closed := mono.closed_integer typed visited.reached site
  cases op <;> first | trivial | contradiction | exact mono.instantiated typed visited site

theorem ResolvedProgram.decline (ready : ResolvedProgram p) : ResolvedProgram p.declineAssembly := by
  intro q member
  obtain ⟨a,hit,rfl⟩ := List.mem_map.mp member
  by_cases asm : a.decl.isAssembly
  · rw [(CheckedProc.assembly_declined asm).2]
    simp [Instructions,Resolved]
  · rw [CheckedProc.assembly_kept asm]
    exact ready a hit

theorem Validation.executable (cert : Validation src linked graph names root)
    (library : ResolvedProgram cert.keys.library) (typed : Typing.WellTyped graph root n) : Executable graph root n :=
  Executable.aligned cert.backward (fun _ member => cert.instructions library member) typed

theorem Validation.plain (cert : Validation src linked graph names root) (empty : cert.keys.requests = []) :
    ResolvedProgram cert.keys.library := by
  unfold ResolvedProgram
  rw [cert.empty_library empty]
  simp

end Vive.Compiler.Correspondence.Selection
