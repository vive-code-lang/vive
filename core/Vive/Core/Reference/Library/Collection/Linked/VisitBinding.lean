-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Visit
import Vive.Core.Reference.Library.Collection.Linked.VisitCode

/-! Interpret the physical vacancy and its restoration. Incoming
    values may be arbitrary records, buffers or resource owners. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
def backing (a : Arena) := Value.indexed a.count a.rows
namespace Context
variable (r : Context)
@[simp] theorem focus : evaluate r.input Code.current=r.node := rfl
@[simp] theorem consume : value r.input Code.incoming=r.incoming := rfl
@[simp] theorem rows : value r.input (store Code.rows)=backing r.arena := rfl
theorem cursor (x : Term) (n : Scalar) : value r.input (Code.cursor x n)=Value.record [value r.input x,.word (evaluate r.input n)] := by
  change Value.record [_,value r.input (bits n)] = _; rw [Laws.evalBits]; rfl
@[simp] theorem current : value r.input Code.cur=point r.arena r.node := rfl
@[simp] theorem owned (v : Term) : value r.input (Code.own v)=owner (value r.input v) r.iter := rfl
@[simp] theorem holder : value r.input Code.holder=owner r.arena.pack r.iter := rfl
theorem wrap (v : Term) (n : Scalar) (back : Bool) :
    value r.input (tuple (v::Code.tr back n))=owner (value r.input v) (r.iter.advance back (evaluate r.input n)) := by
  have all (xs : List Term) : value r.input (tuple xs)=Value.record (xs.map (value r.input)) := Adapter.Payload.value_tuple ..
  cases back <;> simp only [all,Code.tr,Code.triple,List.map_cons,List.map_nil,Bool.false_eq_true,↓reduceIte,Laws.evalBits,Laws.evaluateSub] <;> rfl

private theorem pack (d : Mutation.Request) (xs : Array (Option Value))
    (h : (d.result r.input).table=Value.indexed (Store.count xs) xs) :
    value r.input (Code.changed d)=({r.arena with rows:=xs} : Arena).pack := by
  unfold Code.changed Code.arena Arena.pack
  change Value.record ((d.result r.input).table :: _) = _
  rw [h]; rfl

theorem opening {n : Node} (h : Resident r.arena n) (p : evaluate r.input pos = n.id) :
    (Code.takeSlot pos).result r.input = Mutation.return_ (backing (r.arena.erase n)) n.item := by
  have nz : evaluate r.input pos≠0 := by rw [p]; exact positive h
  have count : r.arena.count-1=(r.arena.erase n).count := by have := removed h; omega
  change Mutation.Edit.vacate.perform (backing r.arena) (index r.input (pos-1)) _=_
  rw [position r nz,p]
  simp only [backing,Mutation.Edit.perform,occupied h,Option.join,Option.bind,count]
  rfl
theorem vacancy {n : Node} (h : Resident r.arena n) (p : evaluate r.input pos = n.id) :
    value r.input (Code.changed (Code.takeSlot pos))=(r.arena.erase n).pack := by
  exact pack r _ _ (congrArg Mutation.Update.table (opening r h p))
theorem accepts {n : Node} (h : Resident r.arena n) (p : evaluate r.input pos = n.id) :
    Question.test r.input (.edit (Code.takeSlot pos)) := by simp [Question.test,opening r h p,Mutation.return_]
theorem yields {n : Node} (h : Resident r.arena n) (p : evaluate r.input pos = n.id) :
    value r.input (Code.takeSlot pos).removed=n.item := congrArg Mutation.Update.item (opening r h p)
theorem wrap_ {n : Node} (h : Resident r.arena n) (p : evaluate r.input pos = n.id) :
    value r.input (Code.cursor (Code.changed (Code.takeSlot pos)) pos)=visit r.arena n := by
  rw [cursor,vacancy r h p,p]; rfl

theorem fill (h : r.node≠0) (open_ : r.arena.rows[slot r.node]?=some none) :
    (Code.putSlot.result r.input)=Mutation.return_ (backing (r.arena.set r.node (some r.incoming))) := by
  have count : (r.arena.set r.node (some r.incoming)).count=r.arena.count+1 := Sparse.Occupancy.add open_ r.incoming
  change Mutation.Edit.occupy.perform (backing r.arena) (index r.input (Code.current-1)) r.incoming=_
  rw [position (n:=Code.current) r h,focus]
  simp only [backing,Mutation.Edit.perform,open_,count]
  rfl
theorem filled (h : r.node≠0) (open_ : r.arena.rows[slot r.node]?=some none) :
    value r.input Code.target=(r.arena.set r.node (some r.incoming)).pack :=
  pack r _ _ (congrArg Mutation.Update.table (fill r h open_))
end Context
namespace Visit.Return
variable (r : Return) (i : Iter)
theorem fill : (Code.putSlot.result (r.context i).input)=Mutation.return_ (backing r.after) := by
  rw [Context.fill _ (positive r.resident) (empty_ r.resident)]
  change Mutation.return_ (backing ((r.arena.erase r.node).fill r.node r.value))=_
  rw [restore]; rfl
theorem accepts : Question.test (r.context i).input (.edit Code.putSlot) := by simp [Question.test,fill,Mutation.return_]
theorem restored : Collection.value (r.context i).input Code.target=r.after.pack := by
  rw [Context.filled _ (positive r.resident) (empty_ r.resident)]
  change ((r.arena.erase r.node).fill r.node r.value).pack=_
  rw [restore]; rfl
end Visit.Return
end Linked

end Vive.Core.Reference.Library.Collection
