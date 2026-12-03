-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Views

/-!
# Host projections in a resource expression

A host field selects its declared position in the referenced record.
A subscript evaluates its parent before its index, which can itself
consume an owner. The bounds check uses the captured slice.
-/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference

theorem Atom.element_value (root : Atom.value env parent = some (.slice cells first stop))
    (index_ : Atom.value env index = some (.word pos)) (valid : stop ≤ cells.size) :
    Atom.value env (.element parent index) = if first + pos.toNat < stop then cells[first + pos.toNat]? else none := by
  simp only [Atom.value,root,index_,Option.bind_some,bind]
  by_cases bounds : first + pos.toNat < stop
  · have inside : first + pos.toNat < cells.size := by omega
    simp [bounds,Nat.not_le.mpr bounds,inside,getElem!_pos cells (first + pos.toNat) inside]
  · simp [bounds,Nat.le_of_not_gt bounds]

theorem Agrees.hostField (agree : Agrees env regs s)
    (ran : runOp policy s m (.host (.field dst src name label position)) = .ok out) :
    out.ok = true ∧ Agrees env (regs.set! dst (.field (.deref regs[src]!) position)) out.slots := by
  obtain ⟨⟨_,_⟩,get,done⟩ := Result.bind_ok ran
  obtain ⟨parent,read,lookup⟩ := Result.bind_ok get
  split at lookup <;> try contradiction
  split at lookup <;> try contradiction
  rename_i field_ found
  cases lookup
  cases done
  exact ⟨rfl,agree.put (by simp [Atom.value,agree.live read,found]) dst⟩

theorem Agrees.hostGet (agree : Agrees env regs s)
    (ran : runOp policy s m (.host (.get dst src index)) = .ok out) :
    let item := Atom.element regs[src]! (regs.read index)
    (Test.present item).value env = some out.ok ∧ Agrees env (if out.ok then regs.set! dst item else regs) out.slots := by
  obtain ⟨⟨_,_⟩,get,done⟩ := Result.bind_ok ran
  obtain ⟨parent,read,lookup⟩ := Result.bind_ok get
  split at lookup <;> try contradiction
  obtain ⟨pos,index_,fetch⟩ := Result.bind_ok lookup
  dsimp only at fetch
  dsimp only
  rw [Test.present_value]
  split at fetch
  · rename_i bound
    cases fetch
    cases done
    exact ⟨by simp [Atom.value,agree.live read,agree.read index_,bound],agree⟩
  · rename_i bound
    cases fetch
    cases done
    refine ⟨by simp [Atom.value,agree.live read,agree.read index_,bound],agree.put ?_ dst⟩
    simp [Atom.value,agree.live read,agree.read index_,bound]

end Vive.Compiler.Correspondence.Marked

