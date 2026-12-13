-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.PC

/-! A typed fault instruction comes from an ordinary worker.
    The synthetic table has a fixed lookup and two returns.
    A source map and a provider carry a signature at this stage. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Core
open Vive.Core.Syntax (RawProc)
open Vive.Frontend (Vocabulary Inputs procedure decorate)
open Header (bind_iff)

structure Direct (r : RawProc) : Prop where
  map : r.byteMap = none
  table : r.tableWidth = none
  method : r.isMethod = false
  leaf : r.nativeLeaf = none

def ContainsFault (p : Proc) := ∃ row ∈ p.body.toList, row.words = ["fault"]

theorem ContainsFault.of_hit (hit : (p : Proc).body[(pc : Nat)]? = some row) (fault : row.words = ["fault"]) : ContainsFault p :=
  ⟨row,List.mem_of_getElem? (i := pc) (by simpa using hit),fault⟩

theorem ContainsFault.nonempty (h : ContainsFault p) : p.body ≠ #[] := by
  intro e
  simp [ContainsFault,e] at h

private theorem bare (m : MapSpec) : (m.declaration name origin loc private_).body = #[] := by
  simp [MapSpec.declaration,MapSpec.procedure,Id.run]

private theorem table (run : WordTable.procedure name file loc hidden width rows sourceName = .ok p) : ¬ContainsFault p := by
  unfold WordTable.procedure at run
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  split at run <;> cases run
  rintro ⟨r,mem,fault⟩
  simp [WordTable.worker] at mem
  rcases mem with rfl | rfl | rfl
  · exact Body.different "table.lookup" (by decide) fault
  all_goals exact Body.different "return" (by decide) fault

theorem fault_direct (run : read v f raw = .ok p) (fault : ContainsFault p) : Direct raw := by
  have has := fault.nonempty
  unfold read procedure Vocabulary.scoped at run
  cases m : raw.byteMap <;> simp only [m,pure_bind] at run
  case some s =>
    cases run
    change (s.declaration raw.name f.path raw.header.location raw.isPrivate).body ≠ #[] at has
    exact (has (bare s)).elim
  cases t : raw.tableWidth <;> simp only [t,pure_bind,bind_pure] at run
  case some w => exact (table run fault).elim
  obtain ⟨sig,_,run⟩ := Result.bind_ok run
  obtain ⟨p0,head,run⟩ := Result.bind_ok run
  obtain ⟨n,h⟩ := Resolved.read_iff.mp (problem_iff.mp head)
  have empty : p0.body = #[] := congrArg Proc.body h.result
  cases meth : raw.isMethod <;> simp only [meth,Bool.false_eq_true,if_true,if_false,pure_bind] at run
  case true => cases run; exact (has empty).elim
  cases leaf : raw.nativeLeaf
  · exact ⟨m,t,meth,leaf⟩
  · simp only [leaf] at run
    repeat' obtain ⟨_,_,run⟩ := Result.bind_ok run
    cases run
    exact (has empty).elim

end ViveProofs.CoreSyntax.Linked

