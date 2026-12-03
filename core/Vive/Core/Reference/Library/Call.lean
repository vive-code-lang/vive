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


/-- An ordinary checked worker selected at a call site. -/
structure Worker (p : Checked) (proof : CheckedProc → Type) where
  name : String
  proc : CheckedProc
  found : findProc p name = .ok proc
  ordinary : proc.decl.nativeLeaf.isSome = false
  cert : proof proc

def Worker.find? (p : Checked) (caller : CheckedProc) (pc : Nat) {proof : CheckedProc → Type}
    (recognize : (proc : CheckedProc) → Option (proof proc)) : Option (Worker p proof) := do
  let name ← target? caller pc
  match hit : findProc p name with
  | .error _ => none
  | .ok proc =>
    if h : proc.decl.nativeLeaf.isSome = false then return ⟨name,proc,hit,h,← recognize proc⟩
    none

theorem Prefix.restore (pref : Prefix out full) (enough : args.length ≤ out.size) :
    restoreArgs start args full = restoreArgs start args out := by
  have slots (is : List Nat) (s : Slots) (k : Nat) (h : k+is.length ≤ out.size) :
      (is.zipIdx k).foldl (fun s (i,j) => s.set! i full[j]!) s =
        (is.zipIdx k).foldl (fun s (i,j) => s.set! i out[j]!) s := by
    induction is generalizing s k with
    | nil => rfl
    | cons i is ih =>
      simp only [List.length_cons] at h
      simp only [List.zipIdx_cons,List.foldl_cons]
      rw [pref.read k (by omega)]
      exact ih _ _ (by omega)
  exact slots args start 0 (by simpa using enough)

theorem Worker.call (w : Worker p proof)
    (site : caller.code[pc]? = some (.step (.call w.name types args []) yes no))
    (passed : (args.map fun i => s[i]!).toArray = values)
    (run_ : Returns p policy n (frame w.proc values) mem ok out after)
    (enough : args.length ≤ out.size)
    (resumed : restoreArgs (moveArgs s args) args out = ready)
    (rest : Returns p policy fuel ⟨caller,if ok then yes else no,ready⟩ after tag output final) :
    Returns p policy (n+1+fuel) ⟨caller,pc,s⟩ mem tag output final := by
  subst values
  exact invoke site (parents := []) rfl w.found w.ordinary run_
    (fun _ pref => (pref.restore enough).trans resumed) rest

end Vive.Core.Reference.Library
