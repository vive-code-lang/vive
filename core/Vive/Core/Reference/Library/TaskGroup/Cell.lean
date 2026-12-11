-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Ports

/-! Connect lane lock and unlock calls to the actual bank, through
    all provider retries. The stored value is the payload of the
    typed descriptor transferred by the selected specialization. -/
namespace Vive.Core.Reference.Library.TaskGroup

open SharedCell (acquired restored full)
open Dialogue (reveal)
open SharedCell.Edit (Endpoint)
open Provider (Oracle)
open Provider.Shared (install)
open Dialogue (visible Target)
open Lane (ReturnsAs lockArgs unlockArgs)

variable {dst : Target} {oracle : Oracle σ} {load : σ → Store} {s : Scope}

theorem Ports.lock (port : Ports p oracle load s.id.queue s.element)
    (f : Endpoint p dst (.lock true)) (ty : f.binding.element = s.element)
    (at_ : s.ready load jobs flag h)
    (run : dst.invoke p policy oracle (lockArgs s.id) m h stop mem k) :
    ReturnsAs stop true (acquired s.id.queue jobs) ∧ s.busy load flag k ∧ mem = m := by
  rw [f.toMethod.execution f.ordinary] at run
  unfold Scope.ready at at_
  have start : (load h).bank s.id.queue = .ready s.element (full jobs) := by simp [at_,Scope.state,install]
  obtain ⟨val,ok,transfer,tag,yes,count,tokens,mem,_⟩ :=
    port.shared (c := f.binding) (item := .word 0) (by rw [ty]) (fun _ => resident start) ⟨_,run,rfl⟩
  rw [yes rfl] at transfer tag
  obtain ⟨before,after⟩ := transfer
  rw [start] at before
  have eq := payload_eq (Provider.Shared.Cell.ready.inj before).2
  rw [← eq,←f.binding.body.arity true] at tag
  simp only [at_,ty,Scope.state,install_twice] at after count tokens
  exact ⟨reveal tag,Store.ext after count tokens,mem⟩

theorem Ports.unlock (port : Ports p oracle load s.id.queue s.element)
    (f : Endpoint p dst .unlock) (ty : f.binding.element = s.element)
    (at_ : s.busy load flag h)
    (run : dst.invoke p policy oracle (unlockArgs s.id jobs) m h stop mem k) :
    ReturnsAs stop true (restored s.id.queue) ∧ s.ready load jobs flag k ∧ mem = m := by
  rw [f.toMethod.execution f.ordinary] at run
  obtain ⟨val,ok,transfer,tag,yes,count,tokens,mem,got⟩ :=
    port.shared (c := f.binding) (item := jobs) (by rw [ty]) (fun no => by cases no) ⟨_,run,rfl⟩
  rw [yes rfl,got rfl] at transfer
  obtain ⟨_,after⟩ := transfer
  rw [yes rfl,←f.binding.body.arity true] at tag
  unfold Scope.busy at at_
  simp only [at_,ty,Scope.state,install_twice] at after count tokens
  exact ⟨reveal tag,Store.ext after count tokens,mem⟩

end Vive.Core.Reference.Library.TaskGroup
