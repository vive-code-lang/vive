-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ProcInstance
import Vive.Core.Reference.CallExecution
import Vive.Core.Reference.Library.Body
import Vive.Core.Range.Restoration

namespace Vive.Core.Reference.Library
open Machine

/-- Reconstruct the ordinary call at its checked type tuple. -/
abbrev callOp (target : ProcInstance) (slots : List Nat) : Op :=
  .call target.name target.types slots []

/-- Apply a functional summary to a real call after window preflight. -/
theorem invoke (site : proc.code[pc]? = some (.step (.call name types args windows) yes no))
    (prepared : prepareCall s args windows = .ok (some (values,parents)))
    (found : findProc p name = .ok callee) (ordinary : callee.decl.nativeLeaf.isSome = false)
    (worker : Returns p policy n (frame callee values) mem ok fields after)
    (restore : ∀ slots, Prefix fields slots → restoreArgs (moveArgs s args) args (restoreParents parents slots) = resumed)
    (rest : Returns p policy fuel ⟨proc,if ok then yes else no,resumed⟩ after tag output final) :
    Returns p policy (n+1+fuel) ⟨proc,pc,s⟩ mem tag output final := by
  obtain ⟨slots,run,pref⟩ := worker
  obtain ⟨unused,_,resume⟩ := Machine.prepared_call_exec ⟨proc,pc,s⟩ site prepared found ordinary run []
  simp only [Frame.save, Continuation.resume, restore slots pref] at resume
  exact (rest.extend (by omega)).before (resume fuel)

/-- An ordinary checked worker selected at a call site. -/
structure Worker (p : Checked) (proof : CheckedProc → Type) where
  target : ProcInstance
  proc : CheckedProc
  found : findProc p target.name = .ok proc
  ordinary : proc.decl.nativeLeaf.isSome = false
  cert : proof proc

abbrev Worker.name (w : Worker p proof) := w.target.name

def Worker.find? (p : Checked) (caller : CheckedProc) (pc : Nat) {proof : CheckedProc → Type}
    (recognize : (proc : CheckedProc) → Option (proof proc)) : Option (Worker p proof) := do
  let some (.step (.call name types ..) ..) := caller.code[pc]? | none
  match hit : findProc p name with
  | .error _ => none
  | .ok proc =>
    if h : proc.decl.nativeLeaf.isSome = false then return ⟨⟨name,types⟩,proc,hit,h,← recognize proc⟩
    none

theorem Prefix.restore {out full : Slots} (pref : Prefix out full) (enough : args.length ≤ out.size) :
    restoreArgs start args full = restoreArgs start args out := by
  have values (i : Nat) (inside : i < args.length) : out[i]! = id full[i]! :=
    (pref.read i (Nat.lt_of_lt_of_le inside enough)).symm
  simpa using Range.restore_map id start args full values

/-- Restore every actual from its returned field. The writes overwrite all
    slots vacated on entry, so callers can reason from the original frame. -/
theorem Worker.call (w : Worker p proof)
    (site : caller.code[pc]? = some (.step (.call w.name types args []) yes no))
    (passed : (args.map fun i => s[i]!).toArray = values)
    (run_ : Returns p policy n (frame w.proc values) mem ok out after)
    (enough : args.length ≤ out.size)
    (resumed : restoreArgs s args out = ready)
    (rest : Returns p policy fuel ⟨caller,if ok then yes else no,ready⟩ after tag output final) :
    Returns p policy (n+1+fuel) ⟨caller,pc,s⟩ mem tag output final := by
  subst values
  exact invoke site (parents := []) rfl w.found w.ordinary run_
    (fun _ pref => (pref.restore enough).trans ((Range.restore_moved s out args).trans resumed)) rest

end Vive.Core.Reference.Library
