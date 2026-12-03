-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Sites.Concrete
import ViveProofs.Diagnostics.SourceRows.Origin
import Vive.Core.KeyLower.Reuse
import Vive.Core.Instantiation.ReachProof

/-! A demanded structural helper has a reachable operand in the discovered instance list. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

open KeyLower

/-- A reachable key operation in an actual selected instance. -/
structure Operand (g : Checked) (all : List ProcInstance) where
  instance_ : ProcInstance
  selected : instance_ ∈ all
  worker : CheckedProc
  chosen : g.procedure instance_.name = .ok worker
  items : List (Instr × Nat)
  reachable : worker.reachable = .ok items
  pc : Nat
  operation : Instr
  visited : (operation,pc) ∈ items
  kind : Keys.Kind
  slot : Nat
  operand : keyOperand? operation = some (kind,slot)

theorem Operand.instruction (o : Operand g all) :
    o.worker ∈ g.procs ∧ ProcFlow.Visited o.worker.code o.pc ∧ o.worker.code[o.pc]? = some o.operation := by
  obtain ⟨_,vis,ins⟩ := (CheckedProc.reachable_iff o.reachable).mp o.visited
  exact ⟨KeyLower.procedure_member o.chosen,vis,ins⟩

private theorem absent (h : ¬Nonempty (Operand g all)) (m : x ∈ all) (found : g.procedure x.name = .ok q)
    (live : q.reachable = .ok items) (op : (ins,pc) ∈ items) : keyOperand? ins = none := by
  cases at_ : keyOperand? ins with
  | none => rfl
  | some k =>
    obtain ⟨kind,slot⟩ := k
    exact (h ⟨⟨x,m,q,found,items,live,pc,ins,op,kind,slot,at_⟩⟩).elim

theorem empty_requests (ok : requests g all = .ok keys) (h : ¬Nonempty (Operand g all)) : keys = [] := by
  unfold requests at ok
  obtain ⟨found,scan,ok⟩ := Result.bind_ok ok
  cases Except.ok.inj ok
  apply SourceRows.loop (· = []) scan rfl
  intro x m v prior
  unfold Result.Ensures
  intro s step
  obtain ⟨q,proc,step⟩ := Result.bind_ok step
  split at step
  · cases Except.ok.inj step; exact prior
  simp only [pure_bind] at step
  obtain ⟨items,live,step⟩ := Result.bind_ok step
  obtain ⟨result,read,step⟩ := Result.bind_ok step
  cases Except.ok.inj step
  apply SourceRows.loop (· = []) read prior
  rintro ⟨ins,idx⟩ site acc kept
  simp only [absent h m proc live site,Result.ensures_pure]
  exact kept

structure Dependency (g : Checked) (root : String) where
  all : List ProcInstance
  selected : concreteInstances g root = .ok all
  operand : Operand g all

def noKeys (g : Checked) := g.procs.all fun q => q.code.toList.all (fun op => (keyOperand? op).isNone)

theorem noKeys.independent (no : noKeys g) : ¬Nonempty (Dependency g root) := by
  rintro ⟨d⟩
  obtain ⟨mem,_,hit⟩ := d.operand.instruction
  have valid := List.all_eq_true.mp no _ mem
  have op := List.all_eq_true.mp valid d.operand.operation (by simpa using Array.mem_of_getElem? hit)
  simp [d.operand.operand] at op

theorem required {s : Sites.Recheck g root inst} (selected : concreteInstances g root = .ok inst)
    (keys : s.keys ≠ []) : Nonempty (Dependency g root) := by
  apply Classical.byContradiction
  intro absent
  apply keys
  exact empty_requests s.requested (fun ⟨op⟩ => absent ⟨⟨inst,selected,op⟩⟩)

end ViveProofs.Diagnostics.Specialization
