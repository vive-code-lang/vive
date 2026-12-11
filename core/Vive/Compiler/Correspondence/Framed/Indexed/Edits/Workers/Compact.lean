-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Front

/-! Four primitive transfers exchange the selected resident with
    the edited row, retaining the other elements and capacity. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
open Core Reference

variable {x : Input} {t : Transfer} {owner : Atom}

theorem Input.len (buffer : x.isBuffer base) (slot : liveAt s root = .ok (x.holder base)) :
    runOp p s m (.len d root) = .ok ⟨true,s.set! d (some (.word (x.cells base).size.toUInt64)),m⟩ := by
  rw [buffer] at slot
  simp [runOp,readLength,slot,bind,Except.bind,pure,Except.pure]

theorem Row.start (row : Row x base k t owner) (buffer : x.isBuffer base) (slot : liveAt s root = .ok (x.holder base))
    (pos : readArg s at_ = .ok (x.numbers.value k)) :
    runOp p s m (.compactOpen d root at_) =
      .ok ⟨true,(s.set! root none).set! d (some (x.get (.opened base k))),m⟩ := by
  rw [buffer] at slot
  have valid : (x.numbers.value k).toNat ≤ (x.cells base).size := Nat.le_of_lt row.bound
  rw [compactOpen_at _ _ _ _ _ _ _ _ _ slot pos,if_pos valid]
  rfl

theorem Row.take (row : Row x base k t owner) (opened : liveAt s c = .ok (x.get (.opened base k))) :
    runOp p s m (.compactNext c d) =
      .ok ⟨true,(s.set! c (some (x.get (.taken base k)))).set! d (some (t.old.value x.env)),m⟩ := by
  change liveAt s c = .ok (.compact (x.cap base) (.startAt (x.cells base) (x.first k))) at opened
  simp only [runOp,readCompact,opened,takeOne _ row.before,bind,Except.bind,pure,Except.pure]
  rfl

theorem Row.keep (row : Row x base k t owner) (exposed : liveAt s c = .ok (x.get (.taken base k)))
    (item : liveAt s i = .ok (t.item.value x.env)) :
    runOp p s m (.compactKeep c i) =
      .ok ⟨true,(s.set! c (some (x.get (.kept base k owner)))).set! i none,m⟩ := by
  change liveAt s c = .ok (.compact (x.cap base) (taken (x.cells base) (x.first k))) at exposed
  simp only [runOp,readCompact,exposed,item,row.put,keepOne,bind,Except.bind,pure,Except.pure]

theorem Row.close (row : Row x base k t owner) (slot : liveAt s c = .ok (x.get (.kept base k owner))) :
    runOp p s m (.compactClose d c) =
      .ok ⟨true,(s.set! c none).set! d (some (x.get owner)),m⟩ := by
  rw [row.put] at slot
  simp only [runOp,readCompact,slot,row.after,closeOne _ row.bound,bind,Except.bind,pure,Except.pure]

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
