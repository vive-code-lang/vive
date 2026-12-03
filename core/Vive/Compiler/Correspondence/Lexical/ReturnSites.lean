-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Routes
import Vive.Core.Reference.Provider.Execution

/-! An internal return observed at a call refers to a return instruction
    in its selected worker. The caller can ignore a status with no
    corresponding exit in the worker. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference Region.Reference
namespace Routes

abbrev Exits := Bool → Bool

def admits (p : Checked) (n : String) (ok : Bool) :=
  match Machine.findProc p n with
  | .error _ => false
  | .ok q => q.decl.nativeLeaf.isSome || q.code.toList.any (fun i => match i with | .ret flag => flag == ok | _ => false)

theorem returned (runs : entails calls (Region.Reference.actual p policy oracle))
    (ran : Invoked p oracle calls name args a (.returned ok slots) z) : admits p name ok := by
  have local_ {q : CheckedProc} (found : Machine.findProc p name = .ok q)
      (r : Region.Reference.actual p policy oracle (Machine.frame q args) a.1 a.2 (.returned ok slots) z.1 z.2) :
      admits p name ok := by
    obtain ⟨pc,_,site⟩ := Provider.Execution.history (supplied := fun _ _ _ _ => True) (by unfold Provider.Supplies; intros; trivial) r
    simp only [admits,found,Bool.or_eq_true]
    right
    apply List.any_eq_true.mpr
    have mem := Array.mem_of_getElem? site
    exact ⟨.ret ok,by simpa using mem,by simp⟩
  generalize stop : Machine.Stop.returned ok slots = hit at ran
  cases ran with
  | internal h _ r => rw [←stop] at r; exact local_ h (runs r)
  | external h e r => simp [admits,h,e]

end Routes

end Vive.Compiler.Correspondence.Lexical
