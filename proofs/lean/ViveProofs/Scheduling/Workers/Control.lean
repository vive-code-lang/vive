-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Workers.Readers
import ViveProofs.Scheduling.Workers.Policy

namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency
open Scope.Windows (ParentRoot)

def ParentBody (types : TypeEnv) (fn : CheckedFunction) (xs : Array Stmt) : Option Nat → Prop
  | none => Body types fn .readonly xs
  | some i => Body types fn .extent (xs.extract 0 (i+1)) ∧ Body types fn .editable (xs.extract (i+1) xs.size)

/-- The parent’s controls through its first mutable scope can inspect
    the incoming edit length. The rest of its body can access edited
    bytes. Without a mutable scope its entire body uses readonly mode. -/
theorem frontend_control (ok : Frontend.admit graph provider opts = .ok front) (member : f ∈ front.checked.functions)
    (body : checkedStatements f = some xs) (site : Scope.Within xs group raw) :
    ∃ first edit, scanScopes front.checked.types f xs = .ok (some first,edit) ∧ ParentBody front.checked.types f xs edit := by
  have marked := Scope.Windows.scope_marked (Effects.frontend_effects ok) member body site
  obtain ⟨_,generated⟩ := validated_roots (frontend_validated ok)
  obtain ⟨first,edit,scan,_⟩ := Scope.Windows.task_roots generated member marked body
  obtain ⟨st,hit,at_⟩ := site
  obtain ⟨i,index⟩ := Array.mem_iff_getElem?.mp hit
  obtain ⟨first,rfl⟩ := Option.isSome_iff_exists.mp (Scope.Windows.scan_scope scan index at_).1
  refine ⟨first,edit,scan,?_⟩
  have h := Scope.Windows.task_body generated member marked body scan
  cases edit <;> simpa [Scope.Windows.ParentControl,ParentBody,pure_block_iff] using h

/-- Each scope’s continuation uses the access mode of that scope. -/
theorem frontend_tail (ok : Frontend.admit graph provider opts = .ok front) (member : f ∈ front.checked.functions)
    (body : checkedStatements f = some xs) (site : Scope.Within xs group raw) (plan : Scope.Parsed group raw s) :
    Body front.checked.types f (if (partition? s).isSome then .editable else .readonly) s.tail := by
  obtain ⟨_,_,check⟩ := read_scope (Effects.frontend_effects ok) (frontend_validated ok) member body site
  unfold checkScope at check
  obtain ⟨actual,parsed,check⟩ := Vive.Core.Result.bind_ok check
  have source := (Scope.scope_iff (path := f.path)).mpr plan
  cases Except.ok.inj (source.symm.trans parsed)
  obtain ⟨_,_,check⟩ := Vive.Core.Result.bind_ok check
  cases selected : partition? s <;> simp only [selected,pure_bind] at check
  case' some => obtain ⟨_,_,check⟩ := Vive.Core.Result.bind_ok check
  all_goals
    obtain ⟨_,_,check⟩ := Vive.Core.Result.bind_ok check
    obtain ⟨_,body,_⟩ := Vive.Core.Result.bind_ok check
    exact (pure_block_iff ..).mp body

theorem ValidWorker.body (worker : ValidWorker env fn edit) (source : checkedStatements fn = some xs) :
    Body env fn (if edit then .editable else .readonly) xs := by
  obtain ⟨_,found,_,_,_,_,ok⟩ := worker
  cases Option.some.inj (source.symm.trans found)
  exact ok

theorem ValidWorker.store (worker : ValidWorker env fn edit) (source : checkedStatements fn = some xs)
    (hit : Occurs xs (.store root index value)) : edit = true ∧ ParentRoot fn root := by
  have permit := (worker.body source).store hit
  cases edit
  · cases permit.1
  · exact ⟨rfl,permit.2⟩

private theorem edit_param (ref : ParentRoot fn t) :
    ∃ p ∈ (formals fn).filter (editRoot true), origin fn t = some p.1.name.toSite.key := by
  obtain ⟨p,n,hit,mode,ref⟩ := ref
  refine ⟨(p,n,Ty.view .mutableBytes),?_,ref⟩
  exact List.mem_filter.mpr ⟨Array.mem_toList.mpr hit,by simp [editRoot,mode]⟩

private theorem only {xs : List α} (size : xs.length ≤ 1) (a : x ∈ xs) (b : y ∈ xs) : x = y := by
  cases xs with
  | nil => cases a
  | cons head tail =>
    have empty : tail = [] := by simpa using size
    simp [empty] at a b
    exact a.trans b.symm

theorem ValidWorker.roots (worker : ValidWorker env fn true) (left : ParentRoot fn a) (right : ParentRoot fn b) :
    Scope.Windows.Identical fn a b := by
  obtain ⟨p,pm,pr⟩ := edit_param left
  obtain ⟨q,qm,qr⟩ := edit_param right
  obtain ⟨_,_,_,_,_,bound,_⟩ := worker
  rw [List.countP_eq_length_filter] at bound
  cases only bound pm qm
  exact ⟨_,pr,qr⟩

/-- Each indexed store in a worker goes through its unique original
    edit formal, including stores in distinct branches and loops. -/
theorem ValidWorker.same_store (worker : ValidWorker env fn edit) (source : checkedStatements fn = some xs)
    (one : Occurs xs (.store a i v)) (two : Occurs xs (.store b j w)) : Scope.Windows.Identical fn a b := by
  obtain ⟨rfl,left⟩ := worker.store source one
  have right := (worker.store source two).2
  exact worker.roots left right

end ViveProofs.Scheduling.Workers
