-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Joined.Progress
import Vive.C.Sync.Joined.Plan

/-! Creation establishes two fresh, distinct handles. The parent holds two references to each after cloning, and retires both pairs after either a refused launch or a completed join. A failure of the second allocation releases the first. These calculations identify the entire physical table after each path. -/
namespace Vive.C.Sync.Joined

open Atomic (Heap put)
open Scheduled (History Step Note)
variable {h k : Heap} {id : UInt64} (lib : Atomic.Checked text)

theorem peel (hist : History text h (note::xs) k) : ∃ mid, Step text h note mid ∧ History text mid xs k := by
  cases hist with | step m n => exact ⟨_,m,n⟩

theorem end_ (hist : History text h [] k) : k = h := by cases hist; rfl

include lib

theorem fresh (s : Step text h (created v (some id)) k) : h id = none ∧ k = put h id (some ⟨1,v⟩) := by
  obtain ⟨out,ok,ran,_,rfl⟩ := s
  cases ok
  rw [lib.run] at ran
  cases ran
  exact ⟨by assumption,rfl⟩

theorem denied (s : Step text h (created v none) k) : k = h := by
  obtain ⟨out,_,ran,_,rfl⟩ := s
  rw [lib.run] at ran
  cases ran
  rfl

theorem clone (step : Step text h (cloned id) k) (got : h id = some ⟨1,v⟩) : k = put h id (some ⟨2,v⟩) := by
  have ack_ := received lib step
  simp [Sends,query,cloned,ack,Atomic.Request.op,Atomic.Op.expected,Atomic.Code.eval,Atomic.increased,got] at ack_
  exact ack_.symm

theorem release (step : Step text h (dropped id) k) (got : h id = some ⟨2,v⟩) : k = put h id (some ⟨1,v⟩) := by
  have ack_ := received lib step
  simp [Sends,query,dropped,ack,Atomic.Request.op,Atomic.Op.expected,Atomic.Code.eval,Atomic.decreased,got] at ack_
  exact ack_.symm

theorem free (step : Step text h (dropped id) k) (got : h id = some ⟨1,v⟩) : k = put h id none := by
  have ack_ := received lib step
  simp [Sends,query,dropped,ack,Atomic.Request.op,Atomic.Op.expected,Atomic.Code.eval,Atomic.decreased,got] at ack_
  exact ack_.symm

theorem load_ (step : Step text h (loaded id n) k) (got : h id = some ⟨r,v⟩) : n = v ∧ k = h := by
  have ack_ := received lib step
  simp [Sends,query,loaded,val,Atomic.Request.op,Atomic.Op.expected,Atomic.Code.eval,Atomic.post,Atomic.Access.writes?,got] at ack_
  exact ⟨ack_.1.symm,ack_.2.symm⟩

theorem spawned {p : Pair} (hist : History text h (opening seed p.token p.count) k) :
    p.token ≠ p.count ∧ h p.token = none ∧ h p.count = none ∧ k = p.scene h seed .entry := by
  obtain ⟨_,a,h₁⟩ := peel hist
  obtain ⟨f,rfl⟩ := fresh lib a
  obtain ⟨_,b,h₂⟩ := peel h₁
  obtain ⟨new_,rfl⟩ := fresh lib b
  have diff : p.token ≠ p.count := by intro eq; simp [eq] at new_
  have blank : h p.count = none := by rw [other diff.symm] at new_; exact new_
  obtain ⟨_,c,h₃⟩ := peel h₂
  have first_ := clone lib c (v := 0) (by simp [other diff])
  rw [first_,prior _ diff] at h₃
  obtain ⟨_,d,h₄⟩ := peel h₃
  refine ⟨diff,f,blank,?_⟩
  rw [end_ h₄,clone lib d (v := seed) (by simp),twice]
  rfl

theorem closed {p : Pair} (base : Heap) (t : base p.token = none) (q : base p.count = none) (distinct : p.token ≠ p.count)
    (hist : History text (p.shape base 2 b 2 v) (retired p.token p.count) k) : k = base := by
  let h := put base p.token (some ⟨2,b⟩)
  have unused : h p.count = none := by simp [h,other distinct.symm,q]
  change History _ (put h p.count (some ⟨2,v⟩)) _ _ at hist
  obtain ⟨_,a,h₁⟩ := peel hist
  rw [release lib a (at_put _),twice] at h₁
  obtain ⟨_,a,h₂⟩ := peel h₁
  rw [free lib a (at_put _),twice,erase unused] at h₂
  obtain ⟨_,a,h₃⟩ := peel h₂
  rw [release lib a (at_put _)] at h₃
  simp only [h,twice] at h₃
  obtain ⟨_,a,h₄⟩ := peel h₃
  rw [end_ h₄,free lib a (at_put _),twice,erase t]

end Vive.C.Sync.Joined
