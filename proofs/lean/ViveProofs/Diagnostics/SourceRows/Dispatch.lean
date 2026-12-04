-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.SourceRows.Origin
import ViveProofs.Diagnostics.Dispatch
import ViveProofs.CoreSyntax.Dispatch.Blocks

/-! Dispatch can introduce tests, calls, jumps and tail returns. -/
namespace ViveProofs.Diagnostics.SourceRows
open Vive.Core Check

open Vive.Core.Check.Dispatch

private theorem ordinary (run : expand scope d pc site = .ok blocks) (b) (h : b ∈ blocks) :
    b.line.words ≠ ["fault"] := by
  have ok := CoreSyntax.Dispatch.opcode run h
  intro fault
  simp [fault] at ok

private theorem original (plan : Diagnostics.Dispatch.Plan) : Follows plan.source plan.entry := by
  unfold Diagnostics.Dispatch.Plan.entry
  split
  · exact .refl _
  · exact .new ⟨rfl,by simp [Line.words,Vive.Source.Instruction.words]⟩

private theorem generated (run : Diagnostics.Dispatch.read scope d pc = .ok plan)
    (member : line ∈ plan.generated) : Generated plan.source.location line := by
  obtain ⟨b,h,rfl⟩ := List.mem_map.mp member
  refine ⟨b.located,?_⟩
  unfold Diagnostics.Dispatch.read at run
  obtain ⟨_,ok,run⟩ := Result.bind_ok run
  cases Except.ok.inj run
  apply ordinary (site := d.body[pc]!) (pc := pc) (scope := scope) (d := d) _ b (by simpa using h)
  unfold atSource at ok
  cases check_ : expand scope d pc d.body[pc]! <;> simp [check_,Except.mapError] at ok
  exact congrArg Except.ok ok

theorem dispatched (run : Check.dispatch scope d = .ok out) : Carries d out := by
  obtain ⟨plans,read_,_,rows,layout⟩ := Diagnostics.Dispatch.layout run
  constructor
  · rw [Diagnostics.Dispatch.dispatch_eq,read_] at run
    cases Except.ok.inj run
    suffices ∀ seq base, (List.foldl Diagnostics.Dispatch.applyPlan base seq).location = base.location by apply this
    intro seq
    induction seq with
    | nil => intro b; rfl
    | cons x xs ih =>
      intro b
      rw [List.foldl_cons,ih]
      unfold Diagnostics.Dispatch.applyPlan install
      split <;> rfl
  intro line member
  obtain ⟨idx,h⟩ := Array.mem_iff_getElem?.mp member
  by_cases later : d.body.size ≤ idx
  · obtain ⟨plan,from_,_,ok,hit,_⟩ := Diagnostics.Dispatch.generated_location run later h
    exact .body plan.pc from_ (.new (generated ok hit))
  rw [←Array.getElem?_toList,layout,List.getElem?_append_left, List.getElem?_map] at h
  · obtain ⟨plan,hit,rfl⟩ := Option.map_eq_some'.mp h
    refine .body idx ?_ (original plan)
    simp [←Array.getElem?_toList,←rows,hit]
  · have size := congrArg List.length rows
    simp only [List.length_map, Array.length_toList] at size
    simp [size,Nat.lt_of_not_ge later]

end ViveProofs.Diagnostics.SourceRows
