-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build

/-! The reference policy replaces an assembly leaf with a single
    ordinary refusal return and keeps the lexical lookup key. -/
namespace Vive.Core

def Proc.isAssembly (d : Proc) := d.nativeLeaf matches some (.assembly _)

theorem CheckedProc.assembly_declined {q : CheckedProc} (h : q.decl.isAssembly) :
    q.declineAssembly.decl = {q.decl with nativeLeaf := none} ∧ q.declineAssembly.code = #[.ret false] := by
  unfold Proc.isAssembly at h
  split at h
  · rename_i _ flag
    simp only [declineAssembly, flag]
    exact ⟨rfl,rfl⟩
  · contradiction

theorem CheckedProc.assembly_kept {q : CheckedProc} (h : ¬q.decl.isAssembly) : q.declineAssembly = q := by
  unfold declineAssembly
  split
  · rename_i _ flag
    simp [Proc.isAssembly,flag] at h
  · rfl

@[simp] theorem CheckedProc.declined_name (q : CheckedProc) : q.declineAssembly.decl.name = q.decl.name := by
  unfold declineAssembly
  split <;> rfl

@[simp] theorem Checked.declined_find (p : Checked) (n : String) :
    p.declineAssembly.findProc? n = (p.findProc? n).map CheckedProc.declineAssembly := by
  simp only [findProc?_eq, declineAssembly, List.find?_map, Function.comp_def, CheckedProc.declined_name]

end Vive.Core
