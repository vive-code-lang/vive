-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Body

namespace Vive.Core.Reference.Library
open Machine

def target? (q : CheckedProc) (pc : Nat) : Option String :=
  match q.code[pc]? with
  | some (.step (.call name ..) ..) => some name
  | _ => none

/-- Apply a functional summary to a real call after window preflight. -/
theorem invoke (site : proc.code[pc]? = some (.step (.call name types args windows) yes no))
    (prepared : prepareCall s args windows = .ok (some (values,parents)))
    (found : findProc p name = .ok callee) (ordinary : callee.decl.nativeLeaf.isSome = false)
    (worker : Returns p policy n (frame callee values) mem ok fields after)
    (restore : ∀ slots, Prefix fields slots → restoreArgs (moveArgs s args) args (restoreParents parents slots) = resumed)
    (rest : Returns p policy fuel ⟨proc,if ok then yes else no,resumed⟩ after tag output final) :
    Returns p policy (n+1+fuel) ⟨proc,pc,s⟩ mem tag output final := by
  obtain ⟨slots,run,pref⟩ := worker
  obtain ⟨unused,_,resume⟩ := ParallelReturn.prepared_call_exec ⟨proc,pc,s⟩ site prepared found ordinary run []
  rw [restore slots pref] at resume
  exact (rest.extend (by omega)).before (resume fuel)

theorem Prefix.size (p : Prefix out full) : out.size ≤ full.size := by
  have same := congrArg List.length p
  simp at same
  omega

end Vive.Core.Reference.Library
