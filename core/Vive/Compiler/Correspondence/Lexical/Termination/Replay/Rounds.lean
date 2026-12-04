-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Replay.Decision

/-! Inspect the sequence of states actually visited by a lexical
    loop. Revisiting a state closes a positive-length pure cycle.
    A normal body answer either exits or supplies the next state. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
namespace Replay
variable {send : Dispatch ι Unit} {body : α → Code ι (α ⊕ β)}

private theorem enter : Walk send (.loop body x) (.seq (body x) (Code.resume body)) := ⟨_,.loop,.refl⟩

private theorem advance (step : Route send (body x) (.done y)) : Walk send (.loop body x) (Code.resume body y) :=
  ⟨_,.loop,(Path.nest step).trans (.cons .resume .refl)⟩

private def Visited (send : Dispatch ι Unit) (f : α → Code ι (α ⊕ β)) (states : List α) (x : α) :=
  ∀ prev ∈ states, Walk send (.loop f prev) (.loop f x)

private theorem Visited.add (earlier : Visited send body states x) (next : Walk send (.loop body x) (.loop body y)) :
    Visited send body (x::states) y := by
  intro v h
  rcases List.mem_cons.mp h with rfl|h
  · exact next
  · exact (earlier _ h).then_ next

private def follow [DecidableEq α] (read : (x : α) → Option (Decision send (body x))) (fuel : Nat)
    (states : List α) (x : α) (earlier : Visited send body states x) : Option (Decision send (.loop body x)) :=
  if repeat_ : x ∈ states then some ⟨.infinite,(earlier x repeat_).cycle⟩
  else match fuel with
  | 0 => none
  | n+1 => do
    let found ← read x
    match found with
    | ⟨.infinite,h⟩ => return ⟨.infinite,forever enter.route (nested h _)⟩
    | ⟨.result (.inr v),h⟩ => return ⟨.result v,(advance h).route⟩
    | ⟨.result (.inl y),h⟩ =>
      let step : Walk send (.loop body x) (.loop body y) := advance h
      let after_ ← follow read n (x::states) y (earlier.add step)
      return Decision.from step.route after_

def rounds [DecidableEq α] (read : (x : α) → Option (Decision send (body x))) (fuel : Nat) (x : α) :
    Option (Decision send (.loop body x)) :=
  follow read fuel [] x (by simp [Visited])

end Replay

end Termination

end Vive.Compiler.Correspondence.Lexical
