-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Walk
import ViveProofs.Renderer.Words.Branches
import ViveProofs.ABI.Mapped.Bodies.Frames

/-! The generated C access may omit its local bounds check. Replay
the same Reference edge history against the compiler's closed
inequality certificate on the selected graph. -/
namespace ViveProofs.ABI.Mapped.Bodies
open Vive.Core Native.MappedC Native.MappedC.Bodies Reference
open Vive.C.Mapped

def Path (w : Context) (policy : RunPolicy) (pc : Nat) (slots : Slots) :=
  ∃ init, w.proc.decl.slots.length ≤ init.size ∧ ({} : Optimizer.Elision.Scope).Path w.proc policy init pc slots

namespace Path
variable {w : Context} {policy : RunPolicy} {s : Slots}

theorem enter (shape : s.size = w.proc.decl.slots.length) : Path w policy 0 s := ⟨s,by omega,.enter⟩

theorem next (path : Path w policy pc s) (step : RawStep w.proc policy pc s dst t) : Path w policy dst t := by
  obtain ⟨init,size,prior⟩ := path
  exact ⟨init,size,.edge prior rfl rfl step⟩

theorem visit (path : Path w policy pc s) : ∃ init, Vive.Analysis.Visit (RawStep w.proc policy) init pc s := by
  obtain ⟨init,_,seen⟩ := path
  refine ⟨init,?_⟩
  induction seen with
  | enter => exact .entry
  | edge _ _ _ step ih => exact ih.next step

private theorem extent (h : Holds schema space mem row cells s) (has : (i,.host (.slice el)) ∈ row)
    (src : cells i = some (.sequence v)) : Optimizer.Elision.extent s i = v.count.toNat := by
  have rep := h has
  rw [src] at rep
  generalize e : s[i]?.join = value at rep
  cases rep with
  | sequence _ _ count _ _ =>
    unfold Optimizer.Elision.extent Loops.Incoming.length readLength liveAt
    rw [e]
    simp [bind,Except.bind,pure,Except.pure,Except.toOption,← count]
    omega

theorem inside (path : Path w policy pc s) (skip : w.bounds.get.pcs.contains pc)
    (site : w.proc.code[pc]? = some (.step (.host (.get dst src idx)) y n))
    (current : Holds schema space mem row cells s) (access : Access schema row src idx)
    (ptr : cells src = some (.sequence v)) (word : Body.word cells idx = some value) : value < v.count := by
  obtain ⟨start,size,reached⟩ := path
  obtain ⟨j,pos,idx_⟩ := current.wordAt access.index
  cases Option.some.inj (pos.symm.trans word)
  let a : Optimizer.Access := ⟨.host,src,idx,1⟩
  have found : w.proc.code[pc]?.bind Optimizer.Access.atInstr = some a := by rw [site]; rfl
  have ok := w.bounds.get.guarded (by simp [Optimizer.Elision.Row.Holds]) size reached skip found idx_
    (extent current access.member ptr)
  exact ok

end Path
end ViveProofs.ABI.Mapped.Bodies
