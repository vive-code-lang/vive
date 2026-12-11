-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import Vive.Compiler.Correspondence.ResidentEdit.Dense

/-! Preflight holds a cursor with one resident selected. After the
    handler returns, keeping its row closes the same vacancy. -/
namespace Vive.Compiler.Correspondence.ResidentEdit.Given
open Core Reference
open Framed.Indexed.Edits.Workers (taken kept takeOne keepOne closeOne)
variable {b : Case}

theorem guard_ (u : Given b) (k : b.kind.dense) : decide (u.x.index < u.x.owner.count) = b.present :=
  (u.dense k).check.trans u.hit

theorem length (u : Given b) (k : b.kind = .buffer) (slot : liveAt s src = .ok u.x.owner.value) :
    runOp p s m (.len dst src) = .ok ⟨true,s.set! dst (some (.word u.x.owner.count)),m⟩ := by
  have dense := u.dense (.inl k)
  rw [dense.owner] at slot
  rw [dense.size (u.kind.trans k)]
  simp [runOp,readLength,slot,bind,Except.bind,pure,Except.pure]

theorem cell (u : Given b) (k : b.kind.dense) (ok : b.present = true) :
    u.x.cells[u.x.pos]? = some u.x.old := (u.dense k).cell _ (u.active ok)

theorem bound (u : Given b) (k : b.kind.dense) (ok : b.present = true) : u.x.pos < u.x.cells.size :=
  (Array.getElem?_eq_some_iff.mp (u.cell k ok)).1

theorem start (u : Given b) (k : b.kind.dense) (ok : b.present = true)
    (slot : liveAt s src = .ok u.x.owner.value) (pos : readArg s arg = .ok (u.x.number b.kind.position)) :
    runOp p s m (.compactOpen dst src arg) =
      .ok ⟨true,(s.set! src none).set! dst (some (u.env.object .opened)),m⟩ := by
  have source := u.dense k
  rw [source.owner] at slot
  have at_ := source.position (u.hit.trans ok)
  rw [u.kind] at at_
  rw [compactOpen_at _ _ _ _ _ _ _ _ _ slot pos,at_,if_pos (Nat.le_of_lt (u.bound k ok))]
  rfl

theorem take (u : Given b) (k : b.kind.dense) (ok : b.present = true) (opened : liveAt s c = .ok (u.env.object .opened)) :
    runOp p s m (.compactNext c dst) =
      .ok ⟨true,(s.set! c (some (u.env.object .taken))).set! dst (some u.x.old),m⟩ := by
  change liveAt s c = .ok (.compact u.x.cap (.startAt u.x.cells u.x.pos)) at opened
  simp only [runOp,readCompact,opened,takeOne _ (u.cell k ok),bind,Except.bind,pure,Except.pure]
  rfl

theorem keep (u : Given b) (exposed : liveAt s c = .ok (u.env.object .taken)) (item : liveAt s src = .ok u.y.item) :
    runOp p s m (.compactKeep c src) =
      .ok ⟨true,(s.set! c (some (u.env.object .kept))).set! src none,m⟩ := by
  change liveAt s c = .ok (.compact u.x.cap (taken u.x.cells u.x.pos)) at exposed
  simp only [runOp,readCompact,exposed,item,keepOne,bind,Except.bind,pure,Except.pure]
  rfl

theorem close (u : Given b) (k : b.kind.dense) (ok : b.present = true) (slot : liveAt s c = .ok (u.env.object .kept)) :
    runOp p s m (.compactClose dst c) =
      .ok ⟨true,(s.set! c none).set! dst (some (u.y.owner u.x)),m⟩ := by
  change liveAt s c = .ok (.compact u.x.cap (kept u.x.cells u.x.pos u.y.item)) at slot
  rw [Answer.owner,(u.dense k).replace]
  simp only [runOp,readCompact,slot,closeOne _ (u.bound k ok),bind,Except.bind,pure,Except.pure]

end Vive.Compiler.Correspondence.ResidentEdit.Given
