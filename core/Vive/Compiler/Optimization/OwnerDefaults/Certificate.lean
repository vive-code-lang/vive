-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Selection
import Vive.Compiler.Optimization.OwnerDefaults.Execution

/-! Prove the machine equivalence for the specific set of defaults
    present in the actual worker plans. -/
namespace Vive.Compiler.Optimization.OwnerDefaults
open Core Native Reference
variable {l : Lowering}

def selected (l : Lowering) : Plan := fun name pc => do
  let frame ← l.workerFrames.find? (·.proc.decl.name == name)
  frame.freshOwners[pc]?

private theorem inspect_member (accepted : inspectAll g rows = .ok ()) (h : r ∈ rows) :
    ∃ xs, Proposal.inspect g r = .ok xs := by
  induction rows with
  | nil => contradiction
  | cons row rs ih =>
    simp only [inspectAll] at accepted
    cases got : row.inspect g with
    | error _ => rw [got] at accepted; contradiction
    | ok xs =>
      rw [got] at accepted
      rcases List.mem_cons.mp h with rfl|tail
      · exact ⟨xs,got⟩
      · exact ih accepted tail

theorem certified {pc : Nat} {rs : Initialization.ZeroRanges} (count : certify l = .ok n) (worker : w ∈ l.workerFrames) (plan : w.freshOwners[pc]? = some rs) :
    ∃ q dst words y z regions, l.graph.findProc? w.proc.decl.name = some q ∧
      q.code[pc]? = some (.step (.alloc dst (.lit words)) y z) ∧
      review l.graph ⟨w.proc.decl.name,y,dst,[]⟩ words.toNat rs = .ok regions := by
  have h : Proposal.mk w.proc.decl.name pc rs ∈ proposals l := List.mem_flatMap.mpr
    ⟨w,worker,List.mem_map.mpr ⟨(pc,rs),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr plan,rfl⟩⟩
  have done : inspectAll l.graph (proposals l) = .ok () := by
    unfold certify at count
    cases run : inspectAll l.graph (proposals l) with
    | error _ => simp [run,bind,Except.bind] at count
    | ok _ => rfl
  obtain ⟨regions,ok⟩ := inspect_member done h
  simp only [Proposal.inspect] at ok
  split at ok <;> try contradiction
  rename_i q chosen
  split at ok <;> try contradiction
  exact ⟨q,_,_,_,_,regions,chosen,by assumption,ok⟩

theorem Valid.of_certified (ran : certify l = .ok n) : Valid (selected l) l.graph := by
  intro name pc q dst words y z rs found ins hit
  unfold selected at hit
  cases w : l.workerFrames.find? (·.proc.decl.name == name) with
  | none => simp [w] at hit
  | some f =>
    simp only [w,Option.bind_eq_bind,Option.some_bind] at hit
    have eq := List.find?_some w
    simp only [beq_iff_eq] at eq
    obtain ⟨_,_,_,_,_,regions,target,site,reviewed⟩ := certified ran (List.mem_of_find?_eq_some w) hit
    rw [eq,found] at target
    cases Option.some.inj target
    cases ins.symm.trans site
    exact ⟨regions,by rw [←eq]; exact reviewed⟩

theorem result (ran : certify l = .ok n) (root : l.graph.findProc? name = some q) :
    exec (selected l) data l.graph policy fuel (Machine.frame q args) [] m =
      Machine.exec l.graph policy fuel (Machine.frame q args) [] m :=
  ((Valid.of_certified ran).exec (Linked.enter root) .same fuel).symm

theorem provider_iff (ran : certify l = .ok n) (root : l.graph.findProc? name = some q) :
    Execution (selected l) data l.graph policy oracle (Machine.frame q args) [] m host out mem state ↔
      Provider.Execution l.graph policy oracle (Machine.frame q args) [] m host out mem state :=
  ((Valid.of_certified ran).executed (Linked.enter root) .same).symm

end Vive.Compiler.Optimization.OwnerDefaults
