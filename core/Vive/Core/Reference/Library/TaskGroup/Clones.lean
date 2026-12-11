-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Cell
import Vive.Core.Reference.Library.TaskGroup.Token

/-! Account for the child share and token issued before a launch.
    The release methods consume the borrowed handles and restore
    the counts of the enclosing scope. -/
namespace Vive.Core.Reference.Library.TaskGroup

open SharedCell (handle)
open Dialogue (reveal)
open SharedCell.Edit (Endpoint)
open Cancellation (packed Change Response)
open Dialogue (Target)
open Provider (Oracle)
open Lane (ReturnsAs)
variable {dst : Target} {oracle : Oracle σ} {load : σ → Store} {s : Scope}

def Scope.lent (s : Scope) := {s with shares := s.shares + 1}
def Scope.child (s : Scope) := {s with clones := s.clones + 1}
def Scope.forked (s : Scope) := s.lent.child

def duplicate (x : Option Value) : Slots := #[x,x]
def raw (x : Option Value) : Slots := #[x,none]
def alone (x : Option Value) : Slots := #[x]
def gone : Slots := #[none]
def share (s : Scope) := some (handle s.id.queue)
def key (s : Scope) := packed s.id.token

theorem Ports.retain (port : Ports p oracle load s.id.queue s.element)
    (f : Endpoint p dst .retain) (before : s.ready load jobs flag h)
    (run : dst.invoke p policy oracle (raw (share s)) m h stop mem k) :
    ReturnsAs stop true (duplicate (share s)) ∧ s.lent.ready load jobs flag k ∧ mem = m := by
  rw [f.toMethod.execution f.ordinary] at run
  obtain ⟨val,ok,bank,tag,_,count,tokens,mem,_⟩ :=
    port.shared (c := f.binding) (item := .word 0) rfl (fun no => by cases no) ⟨_,run,rfl⟩
  rw [← f.binding.body.arity ok] at tag
  simp only [SharedCell.Operation.change,ite_self] at bank
  unfold Scope.ready at before
  rw [before] at bank count tokens
  simp only [Scope.state,counted] at count
  rw [writes] at count
  simp only [writeCount,↓reduceIte] at count
  exact ⟨reveal tag,Store.ext bank count tokens,mem⟩

theorem Ports.release (port : Ports p oracle load s.id.queue s.element)
    (f : Endpoint p dst .release) (before : s.lent.ready load jobs flag h)
    (run : dst.invoke p policy oracle (alone (share s)) m h stop mem k) :
    ReturnsAs stop true gone ∧ s.ready load jobs flag k ∧ mem = m := by
  rw [f.toMethod.execution f.ordinary] at run
  obtain ⟨val,ok,bank,tag,_,count,tokens,mem,_⟩ :=
    port.shared (c := f.binding) (item := .word 0) rfl (fun no => by cases no) ⟨_,run,rfl⟩
  rw [← f.binding.body.arity ok] at tag
  simp only [SharedCell.Operation.change,ite_self] at bank
  unfold Scope.ready at before
  rw [before] at bank count tokens
  simp only [Scope.state,Scope.lent,counted] at count
  rw [writes] at count
  simp only [writeCount,↓reduceIte,Nat.add_sub_cancel] at count
  exact ⟨reveal tag,Store.ext bank count tokens,mem⟩

private theorem borrowed {start : Store} (at_ : start = s.state cell flag)
    (resp : Response s.id.token .clone e seen) (move : Change start.tokens e final) :
    seen = .returned true (duplicate (key s)) ∧ final = (s.child.state cell flag).tokens := by
  cases resp
  cases move with
  | cloned live =>
    simp [at_,Scope.state,Cancellation.put] at live
    rw [← live,at_]
    exact ⟨rfl,put_twice⟩

theorem Atomic.clone (f : Atomic p dst .clone) (port : Ports p oracle load id_ ty)
    (at_ : s.ready load jobs flag h)
    (run : dst.invoke p policy oracle (raw (key s)) m h stop mem k) :
    ReturnsAs stop true (duplicate (key s)) ∧ s.child.ready load jobs flag k ∧ mem = m := by
  obtain ⟨_,reply,move,bank,count,mem⟩ := f.effect (id_ := s.id.token) port run
  obtain ⟨seen,tokens⟩ := borrowed at_ reply move
  unfold Scope.ready at at_
  rw [at_] at bank count
  exact ⟨reveal seen,Store.ext bank count tokens,mem⟩

private theorem retired {start : Store} (at_ : start = s.child.state cell flag)
    (resp : Response s.id.token .release e seen) (move : Change start.tokens e final) :
    seen = .returned true gone ∧ final = (s.state cell flag).tokens := by
  cases resp
  cases move with
  | released live =>
    simp [at_,Scope.state,Scope.child,Cancellation.put] at live
    rw [← live,at_]
    exact ⟨rfl,put_twice⟩

theorem Atomic.release (f : Atomic p dst .release) (port : Ports p oracle load id_ ty)
    (at_ : s.child.ready load jobs flag h)
    (run : dst.invoke p policy oracle (alone (key s)) m h stop mem k) :
    ReturnsAs stop true gone ∧ s.ready load jobs flag k ∧ mem = m := by
  obtain ⟨_,reply,move,bank,count,mem⟩ := f.effect (id_ := s.id.token) port run
  obtain ⟨seen,tokens⟩ := retired at_ reply move
  unfold Scope.ready at at_
  rw [at_] at bank count
  exact ⟨reveal seen,Store.ext bank count tokens,mem⟩

end Vive.Core.Reference.Library.TaskGroup
