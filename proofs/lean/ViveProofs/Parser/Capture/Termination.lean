-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Capture.Transition

/-! Termination of captured graph traversal. A fresh open removes one
    file from the finite set of unread documents. Sharing and closing
    shorten the pending list without changing that set. -/
namespace ViveProofs.Parser.Capture
open Vive.Surface.ModuleGraph.Traversal (ReadState loop captured)
open Std (HashMap)

private def unseen (docs : Documents) (byPath : HashMap String Nat) :=
  docs.keys.filter fun k => byPath[k]?.isNone

def measureAt (docs : Documents) (s : ReadState) :=
  ((unseen docs s.byPath).length,s.pending.length)

private theorem filter_lt {xs : List String} (inside : (k : String) ∈ xs) : (xs.filter fun x => k != x).length < xs.length := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : k = x
    · subst x
      simp only [List.filter_cons,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · have tail : k ∈ xs := by simpa [eq] using inside
      simpa [eq] using ih tail

private theorem prune (known : docs[path]? = some text) (fresh : byPath[path]? = none) :
    (unseen docs (byPath.insert path index)).length < (unseen docs byPath).length := by
  have inside : path ∈ unseen docs byPath := by
    simp [unseen,HashMap.mem_keys,HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,fresh,known]
  have reduce : unseen docs (byPath.insert path index) = (unseen docs byPath).filter (fun x => path != x) := by
    unfold unseen
    rw [List.filter_filter]
    congr 1
    funext x
    rw [HashMap.getElem?_insert]
    by_cases same : path = x <;> simp [same]
  rw [reduce]
  exact filter_lt inside

theorem Transition.smaller (h : Transition c docs s (.yield t)) :
    Prod.Lex (· < ·) (· < ·) (measureAt docs t) (measureAt docs s) := by
  cases h with
  | close at_ | share at_ =>
    apply Prod.Lex.right
    simp [ReadState.complete,ReadState.track,at_]
  | open_ _ _ _ fresh source load =>
    cases load
    apply Prod.Lex.left
    exact prune source fresh

theorem traversal_wf (c : Vive.Surface.ModuleCapture) (docs : Documents) :
    WellFounded (fun t s => Transition c docs s (.yield t)) := by
  apply Subrelation.wf (r := InvImage WellFoundedRelation.rel (measureAt docs))
  · intro t s step
    exact step.smaller
  · exact InvImage.wf (measureAt docs) WellFoundedRelation.wf

/-- A finite trace terminates with either a complete state or the
    exact diagnostic produced by the first failing step. -/
inductive Finishes (f : α → Except String (ForInStep α)) : α → Except String α → Prop
  | reject (h : f x = .error e) : Finishes f x (.error e)
  | finish (h : f x = .ok (.done y)) : Finishes f x (.ok y)
  | advance (h : f x = .ok (.yield y)) (rest : Finishes f y out) : Finishes f x out

abbrev capturedStep c docs := Vive.Surface.ModuleGraph.Traversal.advance (captured c docs)

theorem terminates (s : ReadState) : Finishes (capturedStep c docs) s (loop (capturedStep c docs) s) := by
  induction s using (traversal_wf c docs).induction with
  | h s ih =>
    rw [loop]
    cases hit : capturedStep c docs s with
    | error e => exact .reject hit
    | ok x =>
      cases x with
      | done t => exact .finish hit
      | yield t => exact .advance hit (ih t (transition_of hit))

end ViveProofs.Parser.Capture
