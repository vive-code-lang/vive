-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Scan.State
import ViveProofs.Renderer.Views.Counted.Machine
import ViveProofs.Renderer.Scope.Expressions

/-! Each remaining assignment preserves the parameter prefix.
    The stack determines which objects reach the caller. -/
namespace ViveProofs.Renderer.Views.Scan
open Vive C.Views C.Views.Scan
open C.Views.Counted (operand constant bump)

variable {get : Program.Resolver} {w : C.Views.Worker} {m : Heap} {s t : Slots}

private theorem expression (same : Shared w.params.length s t)
    (reads : (C.Scalar.Scoped.references e).all (parameter w)) :
    value (lookup w.vars t) e = value (lookup w.vars s) e := by
  have fit {slot : Option Nat} : slot.any (· < w.params.length) → ∃ i, slot = some i ∧ i < w.params.length := by
    cases slot <;> simp
  unfold value
  rw [Scoped.reads_value e (other:=lookup w.vars s)]
  intro obj mem
  have ok := List.all_eq_true.mp reads obj mem
  unfold parameter at ok
  unfold lookup
  split at ok
  · obtain ⟨i,hit,lt⟩ := fit ok
    simp [getView,hit,readView,same.cells i lt]
  · obtain ⟨i,hit,lt⟩ := fit ok
    simp [hit,readWord,same.cells i lt]
  · contradiction

theorem closure (tail : Tail w loc) (same : Shared w.params.length s t)
    (back : ∀ ok, Program.Delivery n (Program.leave ok t m ks) (Program.leave ok s m ks)) :
    let projected := Program.advance get w ⟨loc,t,m⟩ ks
    let actual := Program.scan w ⟨loc,s,m⟩ none ks
    CountedLoop.Follows projected actual ∨ Program.Delivery n projected actual := by
  cases tail with
  | ret hit =>
    right
    simp only [Program.advance,Program.ordinary,Program.scan,step,hit,Block.eval,Option.some_bind]
    exact back _
  | @put _ place expr label_ hit reads more =>
    left
    have val := expression same reads
    have row : w.fetch loc = some (Counted.Statement.assign place expr label_).block := hit
    rw [CountedLoop.project (f:=⟨loc,t,m⟩) row]
    simp only [Program.scan,step,hit,Option.some_bind,Counted.Statement.block,Block.eval,val]
    cases value (lookup w.vars s) expr with
    | none => exact .same
    | some x =>
      simp only [Option.bind_eq_bind,Option.some_bind]
      rcases same.publish w.vars place x with ⟨a,b⟩ | ⟨left,right,a,b,h⟩
      · rw [a,b]; exact .same
      · rw [a,b]; exact .comparing (.done more h)

end ViveProofs.Renderer.Views.Scan
