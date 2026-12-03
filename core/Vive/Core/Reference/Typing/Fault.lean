-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Terminal
import Vive.Core.Reference.Typing.Control

/-! The fault flag from a well-typed graph includes each possible
    explicit fault of the actual provider-extended interpreter,
    including one reached in a nested invocation. -/
namespace Vive.Core.Reference.Typed

open Typing

private theorem name_of {p : Checked} (h : p.findProc? name = some q) : q.decl.name = name := by
  rw [Checked.findProc?_eq] at h
  simpa using List.find?_some h

private theorem direct (typed : WellTyped p root n) (atPC : Reached p root n q pc)
    (fetch : q.code[pc]? = some ins)
    (raises : (ins.faultArgsWith (fun name _ => n.faulty.contains name)).isSome) : q.decl.name ∈ n.faulty := by
  obtain ⟨_,_,_,read,permits,_⟩ := site typed atPC
  cases Option.some.inj (read.symm.trans fetch)
  exact permits.2.1 raises

private theorem caller (typed : WellTyped p root n) (atPC : Reached p root n q pc)
    (fetch : q.code[pc]? = some (.step (.call name ts xs ws) y z))
    (callee : p.findProc? name = some child) (marked : child.decl.name ∈ n.faulty) : q.decl.name ∈ n.faulty := by
  rw [name_of callee,Std.HashSet.mem_iff_contains] at marked
  exact direct typed atPC fetch (by simp [Instr.faultArgsWith,marked])

theorem propagation (typed : WellTyped p root n) (atPC : Reached p root n q pc)
    (flag : q.decl.name ∈ n.faulty) : root ∈ n.faulty := by
  induction atPC with
  | enter h => rwa [name_of h] at flag
  | next _ _ _ ih => exact ih flag
  | call parent site_ callee _ ih => exact ih (caller typed parent site_ callee flag)
  | callback parent site_ callee callback target _ ih =>
    apply ih
    apply caller typed parent site_ callee
    have mem := callee
    rw [Checked.findProc?_eq] at mem
    obtain ⟨_,_,_,_,handler⟩ := (typed.atProc _ (List.mem_of_find?_eq_some mem)).1
    obtain ⟨_,_,_,requires⟩ := handler _ (Option.mem_toList.mpr callback)
    exact requires ((name_of target) ▸ flag)

/-- Every reached instruction whose transfer can raise a fault, including
    calls to faulting children, contributes the root's fault flag. -/
theorem prefix_fault (typed : WellTyped p root n) (dispatch : Dispatch p root n policy)
    (lookup : p.findProc? root = some q) (promised : Provider.Supplies p oracle PromisedExit)
    (run : Provider.Prefix p policy oracle q args m host f stack mem state)
    (here : f.proc.code[f.pc]? = some ins)
    (raises : (ins.faultArgsWith (fun name _ => n.faulty.contains name)).isSome) :
    root ∈ n.faulty := by
  obtain ⟨_,position⟩ := prefix_position typed dispatch lookup promised run
  exact propagation typed position.reached (direct typed position.reached here raises)

theorem fault_marked (typed : WellTyped p root n) (dispatch : Dispatch p root n policy)
    (lookup : p.findProc? root = some q) (promised : Provider.Supplies p oracle PromisedExit)
    (run : Provider.Execution p policy oracle (Machine.frame q args) [] m host (.fault why) mem state) :
    root ∈ n.faulty := by
  obtain ⟨_,_,_,_,path,hit⟩ := run.fault_site
  exact prefix_fault typed dispatch lookup promised path hit rfl

/-- A typed entry outside the fault set can only complete at an
    ordinary return. This claim needs only the provider's promised
    statuses, independent of all initial physical layouts. -/
theorem ordinary_exit (typed : WellTyped p root n) (dispatch : Dispatch p root n policy)
    (lookup : p.findProc? root = some q) (promised : Provider.Supplies p oracle PromisedExit)
    (safe : root ∉ n.faulty)
    (run : Provider.Execution p policy oracle (Machine.frame q args) [] m host stop mem state) :
    ∃ ok slots, stop = .returned ok slots := by
  cases stop with
  | returned b s => exact ⟨b,s,rfl⟩
  | fault why => exact (safe (fault_marked typed dispatch lookup promised run)).elim

/-- Every live activation under a fault-free root has an instruction,
    and its own unwind classification is empty. -/
theorem prefix_clean (typed : WellTyped p root n) (dispatch : Dispatch p root n policy)
    (lookup : p.findProc? root = some q) (promised : Provider.Supplies p oracle PromisedExit) (safe : root ∉ n.faulty)
    (run : Provider.Prefix p policy oracle q args m host f stack mem state) :
    ∃ ins, f.proc.code[f.pc]? = some ins ∧ ins.faultArgsWith (fun name _ => n.faulty.contains name) = none := by
  obtain ⟨_,position⟩ := prefix_position typed dispatch lookup promised run
  obtain ⟨_,_,ins,found,permitted,_⟩ := site typed position.reached
  refine ⟨ins,found,?_⟩
  cases raised : ins.faultArgsWith (fun name _ => n.faulty.contains name)
  · rfl
  · exact (safe (propagation typed position.reached (permitted.2.1 (by simp [raised])))).elim

end Vive.Core.Reference.Typed
