-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Scan.State
import ViveProofs.Renderer.Views.Counted.Machine

/-! The private helper can finish through an arbitrary sequence
    of constant assignments. The parameter slots agree at each
    step and restore the same caller frame on return. -/
namespace ViveProofs.Renderer.Views.Scan
open Vive C.Views C.Views.Scan
open C.Views.Counted (operand constant bump)

variable {get : Program.Resolver} {w : C.Views.Worker} {m : Heap} {s t : Slots}

theorem closure (tail : Tail w loc) (same : Shared w.params.length s t) (back : Returning w.params.length ks) :
    CountedLoop.Follows (Program.advance get w ⟨loc,t,m⟩ ks) (Program.scan w ⟨loc,s,m⟩ none ks) := by
  cases tail with
  | ret hit =>
    simp only [Program.advance,Program.ordinary,Program.scan,step,hit,Block.eval,Option.some_bind]
    change CountedLoop.Follows (Program.leave _ t m ks) (Program.leave _ s m ks)
    rw [same.leave back]
    exact .same
  | @put _ place ty lit label_ hit more =>
    have val : value (lookup w.vars t) (.literal ty lit) = value (lookup w.vars s) (.literal ty lit) := rfl
    have row : w.fetch loc = some (Counted.Statement.assign place (.literal ty lit) label_).block := hit
    rw [CountedLoop.project (f:=⟨loc,t,m⟩) row]
    simp only [Program.scan,step,hit,Option.some_bind,Counted.Statement.block,Block.eval,val]
    cases value (lookup w.vars s) (.literal ty lit) with
    | none => exact .same
    | some x =>
      simp only [Option.bind_eq_bind,Option.some_bind]
      rcases same.publish w.vars place x with ⟨a,b⟩ | ⟨left,right,a,b,h⟩
      · rw [a,b]; exact .same
      · rw [a,b]; exact .comparing ⟨back,.done more h⟩

end ViveProofs.Renderer.Views.Scan
