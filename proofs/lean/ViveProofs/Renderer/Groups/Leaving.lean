-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Groups.Entering

/-!
# Restoring the suspended caller

A returned pointer parameter supplies its actual C object and its Core
slot. A value parameter uses the source call history to establish
that the restored slot equals the original value. Other objects are
outside the references passed to this invocation.
-/
namespace ViveProofs.Renderer.Groups
open Vive.Core Reference Native
open Vive.C.Scalar
open Renderer.Workers
open ScalarC.Group
open ScalarC.Workers (binding)
variable {p : Checked} {texts : List String} {notes : Typing.Notes} {types : List Ty}
variable {b : Bridge p texts} {claims : List Transfers.Formal} {s out : Slots}
variable {store child : Store} {ok : Bool} {i j : Nat} {v : Variable}

abbrev resume (b : Bridge p texts) := b.site.restore b.caller.worker.address

@[simp] theorem restored_size (s : Slots) (xs : List Nat) (out : Slots) :
    (restored s xs out).size = s.size := by simp [restored,restoreArgs_size,moveArgs_size]

private theorem separate (valid : b.Valid notes claims types) (away : i ∉ b.args) (var : binding b.caller.worker i = some v) :
    b.site.referent b.caller.worker.address (b.caller.worker.address v.place) = none := by
  cases hit : b.site.referent b.caller.worker.address (b.caller.worker.address v.place) with
  | none => rfl
  | some j =>
    obtain ⟨bound,pred,_⟩ := List.findIdx?_eq_some_iff_getElem.mp hit
    have ar := valid.2.2.2.2.1.trans (arity valid)
    obtain ⟨k,pos,⟨path⟩⟩ := routeAt valid (ar ▸ bound)
    have diff : k ≠ i := fun eq => away (eq ▸ List.mem_of_getElem? pos)
    have distinct := (indexedMember b.caller).distinct _ _ _ _ path.parent var diff
    have passed := (List.getElem?_eq_some_iff.mp path.actual).2
    simp [passed,distinct] at pred

abbrev History (retention : Transfers.Retention p seeds) (policy : RunPolicy) := Provider.History p policy retention.supply

theorem aligned_resume {r : Transfers.Retention p seeds} (valid : b.Valid notes r.claims types)
    (old : Stored b.caller store s) (next : Stored b.callee child out)
    (hist : History r policy b.callee.proc (input b s) pc out) :
    Stored b.caller (resume b store child) (restored s b.args out) := by
  refine ⟨fun var => by simpa using old.bound var,?_⟩
  intro i v var
  by_cases passed : i ∈ b.args
  · obtain ⟨j,pos⟩ := List.mem_iff_getElem?.mp passed
    obtain ⟨path⟩ := route valid pos
    cases Option.some.inj (var.symm.trans path.parent)
    have sourceBound := old.bound path.parent
    have into := param_binding path.child
    have returned := received (once valid pos) pos sourceBound (next.bound into)
    rw [returned]
    cases hp : path.target.pointer
    · have same := r.kept hist (path.retains hp) b.callee.source
      rw [input,entered_slot pos sourceBound] at same
      rw [same]
      simpa [resume,Invocation.restore,path.reference,hp] using old.object i _ path.parent
    · have obj := next.object j _ into
      rw [(indexedMember b.callee).parameter path.child] at obj
      simpa [resume,Invocation.restore,path.reference,hp,path.same] using obj
  · rw [outside passed]
    simpa [resume,Invocation.restore,separate valid passed var] using old.object i _ var

private theorem supplied_resume (valid : b.Valid notes claims types) (path : returns b.callee ok)
    (pub : SuppliedExit b.callee.proc ok out) (before : Before b notes s) :
    Supplied (b.mask notes (b.resumes ok)) (restored s b.args out) := by
  intro i need inside
  rw [restored_size] at inside
  have bound : i < (b.mask notes (b.resumes ok)).size := by
    obtain ⟨_,found,_⟩ := need
    exact (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨same,changed⟩ := ((atExit valid ok) path).2.2.2 i (List.mem_range.mpr bound) need
  by_cases passed : i ∈ b.args
  · obtain ⟨j,pos⟩ := List.mem_iff_getElem?.mp passed
    obtain ⟨ch⟩ := route valid pos
    have required := changed (i,j) (List.mem_zipIdx_iff_getElem?.mpr pos) rfl
    simp [ch.decl] at required
    obtain ⟨x,slot⟩ := pub _ _ ch.decl required
    have found := received (once valid pos) pos inside (Array.getElem?_eq_some_iff.mp slot).1
    exact ⟨x,found.trans slot⟩
  · simpa only [Present,outside passed] using before i (same passed) inside

theorem ready_resume (current : Ready p root notes b.caller.proc b.pc s)
    (site : b.caller.proc.code[b.pc]? = some (.step (.call b.callee.key.1 types b.args []) b.yes b.no))
    (valid : b.Valid notes claims types) (path : returns b.callee ok) (pub : SuppliedExit b.callee.proc ok out) :
    Ready p root notes b.caller.proc (b.resumes ok) (restored s b.args out) := by
  refine ⟨?_,supplied_resume valid path pub current.supplied⟩
  cases ok with
  | false => exact .next current.reached site (.refusal (((atExit valid false) path).2.2.1 rfl))
  | true => exact .next current.reached site .success

end ViveProofs.Renderer.Groups
