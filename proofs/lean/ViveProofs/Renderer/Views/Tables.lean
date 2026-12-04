-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Table
import ViveProofs.Renderer.Workers.Tables
import ViveProofs.Renderer.Views.Operands

/-! The checked initializer is the Core table. The C subscript
    is evaluated only when the input index lies within the array. -/
namespace ViveProofs.Renderer.Views.Tables
open Vive Core Native Reference ViewC.Group
open C.Views (Guarded)
variable {w : C.Views.Worker} {g : Guarded} {t : WordTable} {i : Nat} {c : C.Views.Slots}
  (spec : Indexes w i t y n g) (st : Storage w.vars.length m s c homes) [Named homes w.vars] (read_ : readArg s (.reg i) = .ok k)
include spec st read_

theorem read : g.step w.vars c = match t.words[k.toNat]? with
    | none => some (g.refusal,c)
    | some x => some (g.finish,c.set! i (some (.word x))) := by
  obtain ⟨place,size,guard_,value_,_⟩ := spec
  have arg : Workers.WordVal (C.Views.lookup w.vars c) (subscript g) k := st.arg read_ place
  have test_ := condition (Workers.outside_test arg size)
  simp only [Guarded.step,guard_,value_,test_,Option.bind_eq_bind,Option.some_bind]
  cases item : t.words[k.toNat]? with
  | none =>
    have bad : ¬ k.toNat < t.words.size := by simpa using item
    simp [bad]
  | some x =>
    have index := (Array.getElem?_eq_some_iff.mp item).1
    have cell := Workers.table_value arg item
    have val : C.Views.value (C.Views.lookup w.vars c) (.index (ScalarC.Workers.table t) (subscript g)) = some x := by
      rw [C.Views.value,cell]
      simp [C.Views.toWord,Workers.word_cast]
    simp [index,val,st.target place x]

end ViveProofs.Renderer.Views.Tables
