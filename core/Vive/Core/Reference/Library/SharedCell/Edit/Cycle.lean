-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Edit.Provider

/-! A completed shared_with call consists exactly of an acquisition,
    the selected editor invocation and release of the edited payload.
    The returned context and status come from that invocation. -/
namespace Vive.Core.Reference.Library.SharedCell.Edit

open Provider (Oracle Invocation Execution)
open Provider.Shared (Bank install)
open Machine (Stop frame)
open Dialogue (Runs Invoked)
variable {id : UInt64} {oracle : Oracle σ} {bank : σ → Bank} {b : Linked p q}

inductive Cycle (b : Linked p q) (oracle : Oracle σ) (bank : σ → Bank) (policy : RunPolicy)
    (id : UInt64) (ctx : Value) (m : Memory) (h : σ) : Stop → Memory → σ → Prop where
  | completed
      (lock : Execution p policy oracle (frame b.lock.proc #[some (handle id),none,none]) [] m h
        (.returned true locked) acquiredMem acquiredHost)
      (payload : Prefix (acquired id old) locked)
      (takes : bank h id = .ready b.lock.binding.element (full old))
      (holds : bank acquiredHost = install (bank h) id (.held b.lock.binding.element))
      (edit : Invocation p policy oracle b.editor.proc #[some ctx,some old] acquiredMem acquiredHost
        (.returned ok edited) editedMem editedHost)
      (context : edited[0]! = some ctx') (value : edited[1]! = some modified)
      (unlock : Execution p policy oracle (frame b.unlock.proc #[some (guardValue id),some modified,none])
        [] editedMem editedHost (.returned true freed) mem k)
      (share : Prefix (restored id) freed)
      (held_ : bank editedHost id = .held b.lock.binding.element)
      (stores : bank k = install (bank editedHost) id (.ready b.lock.binding.element (full modified))) :
      Cycle b oracle bank policy id ctx m h (.returned ok #[some (handle id),some ctx']) mem k

abbrev Returned (p : Checked) (q : CheckedProc) (oracle : Oracle σ) (policy : RunPolicy) (id : UInt64)
    (ctx : Value) (m : Memory) (h : σ) (stop : Stop) (mem : Memory) (k : σ) :=
  ∃ raw, Execution p policy oracle (frame q #[some (handle id),some ctx]) [] m h raw mem k ∧
    Dialogue.visible q.decl.args.length raw = stop

private theorem next (b : SharedEdit.Bindings) (ok : Bool) :
    (if ok then b.finish true else b.finish false) = b.finish ok := by cases ok <;> rfl

theorem Linked.behavior (law : Laws b oracle bank id policy ctx h) (start : Resident (bank h) id) :
    Returned p q oracle policy id ctx m h stop mem k ↔ Cycle b oracle bank policy id ctx m h stop mem k := by
  change Dialogue.Returned p oracle q SharedEdit.inputs (initial id ctx m policy) h stop mem k ↔ _
  rw [SharedEdit.implements b.wrapper (law.sufficient start)]
  simp only [SharedEdit.Bindings.script,Runs.call,ite_self,next]
  simp only [SharedEdit.Bindings.finish,Runs.call,ite_self,Runs.done]
  constructor
  · rintro ⟨_,locked,am,ah,lock,_,ok,edited,em,eh,edit,_,_,freed,_,_,unlock,_,rfl,rfl,rfl⟩
    obtain ⟨item,_,tag,payload,takes,holds⟩ := law.took start lock
    cases tag
    obtain ⟨_,_,ctx',modified,tag,context,value⟩ := law.edited payload takes (by simp [holds,install]) edit
    cases tag
    obtain ⟨_,tag,share,held_,stores⟩ := law.gave payload value unlock
    cases tag
    rw [b.lock.runs,initialArgs] at lock
    rw [b.editor.runs,operands payload] at edit
    rw [b.unlock.runs,handoff payload value] at unlock
    rw [finalArgs share context]
    exact .completed lock payload takes holds edit context value unlock share held_ stores
  · intro t
    cases t with
    | completed lock payload takes holds edit context value unlock share held_ stores =>
      rename_i locked lm lh old ok edits em eh updated modified freed
      refine ⟨true,locked,lm,lh,?_,lockProfile payload,ok,edits,em,eh,?_,editProfile context value,
        true,freed,mem,k,?_,unlockProfile share,?_,rfl,rfl⟩
      · rw [b.lock.runs,initialArgs]; exact lock
      · rw [b.editor.runs,operands payload]; exact edit
      · rw [b.unlock.runs,handoff payload value]; exact unlock
      · rw [finalArgs share context]

end Vive.Core.Reference.Library.SharedCell.Edit
