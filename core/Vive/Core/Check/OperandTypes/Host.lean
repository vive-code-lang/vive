-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Fields
import Vive.HostView.Resolve

namespace Vive.Core.Check.OperandScope
open Result
variable {d : OperandScope} {g : Typing.Env}

theorem Matched.hostSlice (m : Matched d g) :
    Ensures (fun (i,e) => Typed g i (.host (.slice e))) (HostView.slice d n) := by
  unfold HostView.slice
  apply through m.checkedIndex
  rintro i ⟨hi,_⟩
  rw [m.ty]
  split <;> try exact ensures_throw _
  exact (ensures_pure _).mpr ⟨hi,by assumption⟩

theorem Matched.hostField (m : Matched d g) (lookup : SameLookup p.records g.records) :
    Ensures (fun op => Typing.HasOperands g (.host op)) (HostView.field p d a b route) := by
  unfold HostView.field
  split <;> try exact ensures_throw _
  apply ensures_bind.mpr
  intro r found
  unfold findRecord at found
  rw [lookup] at found
  unfold Option.elim at found
  split at found <;> try contradiction
  cases Except.ok.inj found
  by_cases view : r.isHostView <;> simp only [view,Bool.false_eq_true,↓reduceIte,pure_bind] <;> try exact ensures_throw _
  split <;> try exact ensures_throw _
  rename_i j ty selected
  rw [Record.fieldType?_empty] at selected
  obtain ⟨_,hit,eq⟩ := Option.map_eq_some'.mp selected
  cases eq
  obtain ⟨f,cell,name_⟩ := indexedField hit
  repeat' (apply through m.checkedTyped; rintro _ ⟨_,_⟩)
  apply (ensures_pure _).mpr
  apply operands
  · simp_all [Typing.Shape,Typing.Host,Typing.Found,Typing.Env.record,getElem!_def]
  repeat' first | assumption | constructor

end Vive.Core.Check.OperandScope
