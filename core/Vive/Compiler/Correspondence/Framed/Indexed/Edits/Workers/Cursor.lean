-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Compaction

/-! Taking one resident and keeping its replacement reconstructs
    exactly the buffer with a single updated element. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
open Core

def taken (xs : Array α) (i : Nat) : Compaction α := ⟨(xs.toList.take i).toArray,1,xs.toList.drop (i+1)⟩
def kept (xs : Array α) (i : Nat) (v : α) : Compaction α := ⟨(xs.toList.take i).toArray.push v,0,xs.toList.drop (i+1)⟩

theorem takeOne (xs : Array α) (at_ : xs[i]? = some old) : (Compaction.startAt xs i).next = some (old,taken xs i) := by
  rw [←Array.getElem?_toList] at at_
  obtain ⟨bound,hit⟩ := List.getElem?_eq_some_iff.mp at_
  rw [Compaction.startAt,List.drop_eq_getElem_cons bound,hit]
  rfl

theorem keepOne (xs : Array α) (i : Nat) (v : α) : (taken xs i).keep v = some (kept xs i v) := rfl

theorem closeOne (xs : Array α) (bound : i < xs.size) (v : α) : (kept xs i v).close = some (xs.setIfInBounds i v) := by
  have inside : i < xs.toList.length := by simpa using bound
  simp only [kept,Compaction.close,true_or,↓reduceIte,Compaction.finish,Compaction.contents,Compaction.unread_mk]
  congr 1
  rw [←Array.toList_inj]
  simp [List.set_eq_take_append_cons_drop,inside,bound]

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
