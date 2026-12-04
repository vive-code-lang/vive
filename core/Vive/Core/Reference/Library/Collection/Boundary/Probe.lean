-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Boundary.Finish

/-! An active probe borrows the resident(s) at its next candidate
    boundary. The two residents keep their original order even
    when the scan starts from the back. -/
namespace Vive.Core.Reference.Library.Collection

namespace Boundary

open Plan (cut left right)
open Sequence (view loan)
open Adapter (Diagram)
variable {w : Window} {m : Mode} {back : Bool} {p : Point}
local notation "r" => (w.input back p)
local notation "test" => (Question.test r)
private def positions (m : Mode) (back : Bool) :=
  match m with
  | .adjacent => [cut-1,cut]
  | .inclusive => [if back then cut-1 else cut]
private def found (m : Mode) (back : Bool) := Plan.probes (positions m back)
private def miss (m : Mode) := refuse (Plan.probing m)
private theorem middle (v : w.valid) (ok : w.point .adjacent back p) :
    w.low<index r cut ∧ index r cut<w.high ↔ p.size<w.length := by
  rw [Fields.cut_ v ok.2.1]
  cases back <;> simp [Window.point,Window.length,Window.at_,target,limit,Window.valid] at * <;> omega
private theorem member (i : Scalar) (h : index r i<w.source.data.size) : test (.has view i) := by
  rw [Laws.has,Laws.isSome (s:=view) _ rfl,Fields.len]; exact decide_eq_true h
private theorem prev (h : 0<index r cut) : index r (cut-1)=index r cut-1 := Laws.sub _ h
private theorem adjacent (v : w.valid) (ok : w.point .adjacent back p) :
    (Plan.readyProbe .adjacent).eval test =
      (if p.size<w.length then found .adjacent back else miss .adjacent).eval test := by
  have h := middle v ok
  by_cases a : w.low<index r cut
  · by_cases b : index r cut<w.high
    · have live := h.mp ⟨a,b⟩
      have pos : index r cut<w.source.data.size := Nat.lt_of_lt_of_le b v.2
      have past : index r (cut-1)<w.source.data.size := by rw [prev (by omega)]; omega
      simp [Plan.readyProbe,Diagram.eval,Fields.left_ v,Fields.right_ v,a,b,live,member cut pos,member (cut-1) past,found,positions]
    · have done : ¬p.size<w.length := fun top => b (h.mpr top).2
      simp [Plan.readyProbe,Diagram.eval,Fields.left_ v,Fields.right_ v,a,b,done,miss]
  · have done : ¬p.size<w.length := fun top => a (h.mpr top).1
    simp [Plan.readyProbe,Diagram.eval,Fields.left_ v,a,done,miss]
private theorem index_ (v : w.valid) (ok : w.point .inclusive back p) (h : p.size<w.length) :
    index r (if back then cut-1 else cut) = w.at_ back (target .inclusive back p)-1 := by
  have at_ : index r cut=w.at_ back p.size := Fields.cut_ v ok.2.1
  cases back
  · simp [at_,target,limit,Window.at_]; omega
  · have bound : 0<index (w.input true p) cut := by rw [at_]; simp [Window.at_]; unfold Window.length at h; omega
    simp [prev bound,at_,target,limit]
private theorem inclusive (v : w.valid) (ok : w.point .inclusive back p) (active : !p.hit) :
    (Plan.readyProbe .inclusive).eval test =
      (if p.size<w.length then found .inclusive back else miss .inclusive).eval test := by
  by_cases h : p.size<w.length
  · have pending : w.pending p := by simp_all [Window.pending]
    have edge : p.size≠w.length := Nat.ne_of_lt h
    obtain ⟨positive,inside,_⟩ := Window.observed v ok pending
    have ok_ : test (.has view (if back then cut-1 else cut)) := by
      apply member; rw [index_ v ok h]; have := v.2; omega
    simp [Plan.readyProbe,Fields.direction,Diagram.eval,Window.at_edge v ok.2.1,edge,ok_,h,found,positions]
  · have eq : p.size=w.length := Nat.le_antisymm ok.2.1 (Nat.le_of_not_gt h)
    simp [Plan.readyProbe,Fields.direction,Diagram.eval,Window.at_edge v ok.2.1,eq,miss]
private theorem chosen (v : w.valid) (ok : w.point m back p) :
    (Plan.ask_ m).answer r = (if w.pending p then found m back else miss m).eval test := by
  cases stopped_ : p.hit
  · have next : (Plan.readyProbe m).eval test = (if p.size<w.length then found m back else miss m).eval test := by
      cases m
      · exact adjacent v ok
      · exact inclusive v ok (by simp [stopped_])
    simp [Contract.answer,Plan.ask_,Diagram.eval,stopped_,flag,Window.pending,next]
  · simp [Contract.answer,Plan.ask_,Diagram.eval,stopped_,flag,Window.pending,miss]
private theorem items (v : w.valid) (ok : w.point m back p) (ask_ : w.pending p) :
    ((positions m back).map (loan view)).map (value r) = (w.observe m back p).map Value.reference := by
  have h : p.size<w.length := by simp [Window.pending] at ask_; exact ask_.2
  cases m
  · have lt := ((middle v ok).mpr h).1
    have earlier := prev (show 0<index r cut by omega)
    simp [positions,earlier,Fields.cut_ v ok.2.1,Window.observe,Slice.observations,Slice.element,target,limit]
  · simp [positions,index_ v ok h,Window.observe,Slice.observations,Slice.element]
theorem ask_exact (v : w.valid) (ok : w.point m back p) : (Plan.ask_ m).spec r = ask w m back p := by
  unfold Contract.spec
  rw [chosen v ok]
  by_cases h : w.pending p
  · have loans := congrArg (List.map some) (items v ok h)
    simp only [List.map_map] at loans
    simp [h,found,Plan.ask_,Plan.probes,Plan.probing,Diagram.eval,success,interpret,Slice.call,ask,fill]
    simpa [List.map_map,Function.comp_def] using loans
  · simp [h,miss,Plan.ask_,Plan.probing,Diagram.eval,refuse,interpret,Slice.call,ask]
end Boundary

end Vive.Core.Reference.Library.Collection
