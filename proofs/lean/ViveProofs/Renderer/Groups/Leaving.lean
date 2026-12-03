-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Groups.Storage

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

theorem no_reference {f : Member p texts} {site : Invocation} {args : List Nat}
    (back : ∀ (j : Nat) arg, site.args[j]? = some arg →
      ∃ k ∈ args, ∃ src, binding f.worker k = some src ∧ src.place = arg.place)
    (away : i ∉ args) (var : binding f.worker i = some v) :
    site.referent f.worker.address (f.worker.address v.place) = none := by
  cases hit : site.referent f.worker.address (f.worker.address v.place) with
  | none => rfl
  | some j =>
    obtain ⟨bound,pred,_⟩ := List.findIdx?_eq_some_iff_getElem.mp hit
    obtain ⟨k,pos,src,found,eq⟩ := back j _ (getElem?_pos site.args j bound)
    have diff : k ≠ i := fun h => away (h ▸ pos)
    have different := (indexedMember f).distinct _ _ _ _ found var diff
    simp [←eq,different] at pred

private theorem separate (valid : b.Valid notes claims types) (away : i ∉ b.args) (var : binding b.caller.worker i = some v) :
    b.site.referent b.caller.worker.address (b.caller.worker.address v.place) = none := by
  refine no_reference ?_ away var
  intro j arg value
  have bound := (List.getElem?_eq_some_iff.mp value).1
  rw [valid.2.2.2.1,arity valid] at bound
  obtain ⟨k,pos,⟨path⟩⟩ := routeAt valid bound
  cases Option.some.inj (path.actual.symm.trans value)
  exact ⟨k,List.mem_of_getElem? pos,path.source,path.parent,rfl⟩

abbrev History (retention : Transfers.Retention p seeds) (policy : RunPolicy) := Provider.History p policy retention.supply

theorem aligned_resume {r : Transfers.Retention p seeds} (valid : b.Valid notes r.claims types)
    (old : Stored b.caller store s) (next : Cells key b.callee child out)
    (hist : History r policy b.callee.proc (input b s) pc out) :
    Stored b.caller (resume b store child) (restored s b.args out) := by
  refine ⟨fun var => by simpa using old.bound var,?_⟩
  intro i v var
  by_cases passed : i ∈ b.args
  · obtain ⟨j,pos,rest⟩ := received (out := out) passed (old.bound var)
    obtain ⟨path⟩ := route valid pos
    cases Option.some.inj (var.symm.trans path.parent)
    have sourceBound := old.bound path.parent
    have into := param_binding path.child
    have returned := rest (next.bound into)
    rw [returned]
    cases hp : path.target.pointer
    · have same := r.kept hist (path.retains hp) b.callee.source
      rw [input,entered_slot pos sourceBound] at same
      rw [same]
      simpa [resume,Invocation.restore,path.reference,hp] using old.object i _ path.parent
    · have obj := Workers.Aligned.object next j _ into
      rw [view_at key b.callee out (List.getElem?_eq_some_iff.mp path.decl).1] at obj
      rw [(indexedMember b.callee).parameter path.child] at obj
      simpa [resume,Invocation.restore,path.reference,hp,path.same] using obj
  · rw [outside passed]
    simpa [resume,Invocation.restore,separate valid passed var] using old.object i _ var

theorem supplied_after {q : CheckedProc} {args : List Nat} {baseline after_ : Typing.Frame}
    (pub : SuppliedExit q ok out) (setup : Supplied baseline s)
    (sup : Bridge.ProvidesAfter args q.decl baseline after_ ok) :
    Supplied after_ (restored s args out) := by
  intro i need inside
  rw [restored_size] at inside
  have bound : i < after_.size := by
    obtain ⟨_,found,_⟩ := need
    exact (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨same,changed⟩ := sup i (List.mem_range.mpr bound) need
  by_cases used : i ∈ args
  · obtain ⟨j,pos,rest⟩ := received (out := out) used inside
    have req := changed (i,j) (List.mem_zipIdx_iff_getElem?.mpr pos) rfl
    cases cell : q.decl.args[j]? with
    | none => simp [cell] at req
    | some param =>
      obtain ⟨v,slot⟩ := pub _ _ cell (by simpa [cell] using req)
      exact ⟨v,(rest (Array.getElem?_eq_some_iff.mp slot).1).trans slot⟩
  · simpa only [Present,outside used] using setup i (same used) inside

theorem ready_resume (current : Ready p root notes b.caller.proc b.pc s)
    (site : b.caller.proc.code[b.pc]? = some (.step (.call b.callee.key.1 types b.args []) b.yes b.no))
    (valid : b.Valid notes claims types) (path : returns b.callee ok) (pub : SuppliedExit b.callee.proc ok out) :
    Ready p root notes b.caller.proc (b.resumes ok) (restored s b.args out) := by
  have after_ := ((atExit valid ok) path).2.2.2
  refine ⟨?_,supplied_after pub current.supplied after_⟩
  cases ok with
  | false => exact .next current.reached site (.refusal (((atExit valid false) path).2.2.1 rfl))
  | true => exact .next current.reached site .success

end ViveProofs.Renderer.Groups
