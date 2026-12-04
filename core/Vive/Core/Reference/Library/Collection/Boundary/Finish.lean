-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Boundary.Fields

/-! The ready publication exactly carves the visited residents
    from the selected end of the shared window. -/
namespace Vive.Core.Reference.Library.Collection

namespace Boundary

open Sequence (view)
open Plan (cut left right)
open Adapter (Diagram)

variable {w : Window} {back : Bool} {p : Point}
local notation "r" => (w.input back p)
local notation "test" => (Question.test r)
local notation "take_" => (w.piece back p.size)
theorem Window.at_edge (v : w.valid) (h : p.size≤w.length) :
    test (.cmp .eq cut (Plan.edge back))=decide (p.size=w.length) := by
  cases back <;> simp [Plan.edge,Fields.cut_ v h,Fields.left_ v,Fields.right_ v,Window.at_] <;>
    unfold length at * <;> have := v.1 <;> omega
private theorem startPos (v : w.valid) (h : p.size≤w.length) :
    index r (Plan.start back)=(take_).low := by
  cases back <;> simp [Plan.start,Window.piece,Fields.left_ v,Fields.cut_ v h,Window.at_]
private theorem stop (v : w.valid) (h : p.size≤w.length) :
    index r (if back then right else cut)=(take_).high := by
  cases back <;> simp [Window.piece,Fields.right_ v,Fields.cut_ v h,Window.at_]
private theorem pieceValid (v : w.valid) (h : p.size≤w.length) : (take_).valid := by
  cases back
  · exact (Window.partition v h false).2.2.2.2.1
  · exact (Window.partition v h true).2.2.2.2.2.1
private theorem origin : (take_).source=w.source := by cases back <;> rfl
private theorem high (v : w.valid) (h : p.size≤w.length) :
    index r (Plan.start back)+index r (Plan.count back)=(take_).high := by
  have bound := (pieceValid (back:=back) v h).1
  unfold Plan.count
  rw [Laws.sub _ (by rw [startPos v h,stop v h]; exact bound),startPos v h,stop v h]
  exact Nat.add_sub_of_le bound
private theorem publish (v : w.valid) (h : p.size≤w.length) :
    (Plan.publish back).eval test=(Plan.published back).eval test := by
  have bound : (take_).high≤w.source.data.size := by simpa [origin] using (pieceValid (back:=back) v h).2
  simp [Plan.publish,Diagram.eval,high v h,bound]
private theorem descriptor (v : w.valid) (h : p.size≤w.length) :
    value r (part view (Plan.start back) (Plan.count back))=(take_).descriptor := by
  rw [Laws.partValue,high v h,startPos v h]
  simp [Laws.descriptor,Window.descriptor,origin]
private theorem rest : value r (Plan.rest back)=(w.tail back p.size).token := by cases back <;> rfl
private theorem result (v : w.valid) (h : p.size≤w.length) (m : Mode) :
    (Plan.finish_ m).answer r =
      (if w.pending p then refuse Plan.finishArgs else Plan.published back).eval test := by
  have eq : (p.size=w.length)=(¬p.size<w.length) := by apply propext; omega
  cases m <;> cases e : p.hit <;> by_cases live : p.size<w.length <;>
    simp [Plan.finish_,Contract.answer,Diagram.eval,Fields.direction,Window.at_edge v h,e,flag,Window.pending,live,eq,publish v h]
theorem finish_exact (v : w.valid) (h : p.size≤w.length) (m : Mode) :
    (Plan.finish_ m).spec r = finish w back p := by
  unfold Contract.spec
  rw [result v h]
  cases e : w.pending p <;>
    simp [finish,e,Plan.published,success,refuse,Diagram.eval,Plan.finish_,Plan.finishArgs,
      interpret,Slice.call,descriptor v h,rest]
end Boundary

end Vive.Core.Reference.Library.Collection
