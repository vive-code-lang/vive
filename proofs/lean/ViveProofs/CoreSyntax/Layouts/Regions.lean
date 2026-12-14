-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Layouts.Cuts

/-! The scope of a frame cut in a fork, dispatch or parallel
    pair. Leading targets and trailing exits remain outside each
    region. Tail dispatch has no explicit operand region. -/
namespace ViveProofs.CoreSyntax.Layouts.Cuts
open Vive.Frontend.Layouts (bindWords)
open Schemas (Collection)
variable {fs : Vive.Frontend.Layouts.Scope}

private theorem joined_iff (c : Collection ms fs.layouts) (no : ¬DirectCall op) :
    bindWords fs ns (op::ws) = .ok (op::xs) ↔ Joined fs ns op ws xs := by
  simp [bindWords_iff c,Step,no]

private theorem off (word : String) (no : word ∉ ["call","tail","call.isolated"])
    (bad : word.toList.take 12 ≠ "call.permit[".toList) : ¬DirectCall word :=
  fun d => d.different word no bad rfl

private theorem bounds (no : div ∉ (left : List String)) (right : List String) :
    (left ++ div :: right).takeWhile (· != div) = left ∧ (left ++ div :: right).dropWhile (· != div) = div :: right := by
  have all : ∀ w ∈ left, w != div := fun _ m => bne_iff_ne.mpr (fun eq => no (eq ▸ m))
  rw [List.takeWhile_append_of_pos all,List.dropWhile_append_of_pos all]
  simp

/-- The handler, store and index (or four range endpoints) are literal
    operands. Only the remaining state cut can name frame members. -/
theorem handler_iff (c : Collection ms fs.layouts)
    (request : (op,n) ∈ [("edit.call",3),("split.call",3),("ranges.call",6)]) :
    bindWords fs ns (op::ws) = .ok (op::out) ↔
      ∃ xs, Region fs ns directOperand (ws.drop n) xs ∧ ws.take n ++ xs = out := by
  simp at request
  rcases request with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals rw [joined_iff c (off _ (by decide) (by decide))]; rfl

theorem fork_iff (c : Collection ms fs.layouts) :
    bindWords fs ns ("fork" :: left :: right :: "with" :: args) = .ok ("fork" :: out) ↔
      ∃ xs, UntilArrow fs ns args xs ∧ left :: right :: "with" :: xs = out := by
  rw [joined_iff c (off _ (by decide) (by decide))]
  rfl

theorem dispatch_iff (c : Collection ms fs.layouts) (no : "with" ∉ arms) :
    bindWords fs ns ("dispatch" :: tag :: "in" :: (arms ++ "with" :: args)) = .ok ("dispatch" :: out) ↔
      ∃ xs, UntilArrow fs ns args xs ∧ tag :: "in" :: (arms ++ "with" :: xs) = out := by
  rw [joined_iff c (off _ (by decide) (by decide)),Joined,(bounds no args).1,(bounds no args).2]
  simp

theorem parallel_iff (c : Collection ms fs.layouts) (no : "|" ∉ first) :
    bindWords fs ns ("parallel" :: left :: (first ++ "|" :: right :: rest)) = .ok ("parallel" :: out) ↔
      ∃ xs ys, Segments (Item fs ns) first xs ∧ UntilArrow fs ns rest ys ∧ left :: (xs ++ "|" :: right :: ys) = out := by
  rw [joined_iff c (off _ (by decide) (by decide)),Joined,(bounds no _).1,(bounds no _).2]
  simp

theorem taildispatch (c : Collection ms fs.layouts) :
    bindWords fs ns ("taildispatch" :: ws) = .ok ("taildispatch" :: ws) :=
  (joined_iff c (off _ (by decide) (by decide))).mpr rfl

theorem exits (no : "->" ∉ args) :
    UntilArrow fs ns (args ++ "->" :: labels) out ↔
      ∃ xs, Segments (Item fs ns) args xs ∧ xs ++ "->" :: labels = out := by
  rw [UntilArrow,Region,(bounds no _).1,(bounds no _).2]

end ViveProofs.CoreSyntax.Layouts.Cuts
