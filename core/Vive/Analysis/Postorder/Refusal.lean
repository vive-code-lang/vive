-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Postorder.Closure

/-! Although emission is postorder, inspection is in exactly the
    preorder used by the shared reachability reader. A refused transfer
    in that reader yields the same diagnostic in the native traversal. -/
namespace Vive.Analysis.Postorder
open Reachable (Refusal)
variable {α : Type} [BEq α] [Hashable α] [LawfulBEq α] {next : α → Except String (List α)}

private abbrev Frames (α : Type) := List (α × List α)
private abbrev siblings (stack : Frames α) := stack.flatMap Prod.snd

private structure Visited (seen : List α) (stack : Frames α) (f a : Std.HashSet α) : Prop where
  union (t) : t ∈ seen ↔ t ∈ f ∨ t ∈ a
  path : stack.map Prod.fst ⊆ seen

private theorem Visited.push {x : α} (v : Visited seen stack f a) :
    Visited (x::seen) ((x,ws)::stack) f (a.insert x) := by
  constructor
  · intro t
    simp only [List.mem_cons,v.union,Std.HashSet.mem_insert]
    by_cases h : x = t
    · subst x; simp
    · simp [h,Ne.symm h]
  · intro t m
    rcases List.mem_cons.mp m with eq|h
    · exact List.mem_cons.mpr (.inl eq)
    · exact List.mem_cons_of_mem _ (v.path h)

private theorem Visited.pop {x : α} (v : Visited seen ((x,ws)::stack) f a) :
    Visited seen stack (f.insert x) (a.erase x) := by
  constructor
  · intro t
    by_cases eq : x = t
    · subst t
      have h : x ∈ seen := v.path List.mem_cons_self
      simp [h]
    · simpa [Std.HashSet.mem_insert,Std.HashSet.mem_erase,eq,Ne.symm eq] using v.union t
  · exact fun _ h => v.path (List.mem_cons_of_mem _ h)

private theorem Visited.fresh {x : α} (v : Visited seen stack f a) (new_ : seen.contains x = false) :
    ¬f.contains x ∧ ¬a.contains x := by
  have h : x ∉ seen := by simpa using new_
  simpa [v.union,Std.HashSet.mem_iff_contains] using h

private def Raises (next : α → Except String (List α)) (pending seen : List α) (e : String) :=
  ∀ stack todo f a done flag, todo ++ siblings stack = pending → Visited seen stack f a →
    walk next todo stack f a done flag = some (.error e)

private theorem focus (step : ∀ stack todo f a done flag, todo ++ siblings stack = more → Visited seen stack f a →
    walk next (x::todo) stack f a done flag = some (.error e)) : Raises next (x::more) seen e := by
  intro stack
  induction stack with
  | nil =>
    intro todo f a done flag all visited
    simp at all
    subst todo
    exact step [] more _ _ _ _ (by simp) visited
  | cons frame stack ih =>
    obtain ⟨y,ws⟩ := frame
    intro todo f a done flag all visited
    cases todo with
    | nil =>
      rw [walk]
      exact ih _ _ _ _ _ (by simpa using all) visited.pop
    | cons z todo =>
      obtain ⟨rfl,eq⟩ := List.cons.inj all
      exact step _ _ _ _ _ _ eq visited

private theorem raises (failed : Refusal next pending seen tried culprit reason) : Raises next pending seen reason := by
  induction failed with
  | stop new_ why =>
    apply focus
    intro stack todo f a done flag _ visited
    obtain ⟨hf,ha⟩ := visited.fresh new_
    rw [walk,if_neg hf,if_neg ha,why]
  | skip known _ ih =>
    apply focus
    intro stack todo f a done flag eq visited
    have hit := (visited.union _).mp (List.contains_iff_mem.mp known)
    simp only [Std.HashSet.mem_iff_contains] at hit
    rw [walk]
    split
    · exact ih _ _ _ _ _ _ eq visited
    · rw [if_pos (hit.resolve_left (by assumption))]
      exact ih _ _ _ _ _ _ eq visited
  | visit new_ called _ ih =>
    apply focus
    intro stack todo f a done flag eq visited
    obtain ⟨hf,ha⟩ := visited.fresh new_
    rw [walk,if_neg hf,if_neg ha,called]
    apply ih _ _ _ _ _ _ _ visited.push
    simp [eq]

theorem refused (failed : Refusal next roots [] tried culprit reason) :
    walk next roots [] {} {} #[] false = some (.error reason) :=
  raises failed _ _ _ _ _ _ (by simp) ⟨by simp,by simp⟩

theorem refusal (failed : Refusal next roots [] tried culprit reason) : ofRoots roots next = .error reason := by
  simp [ofRoots,refused failed]

omit [LawfulBEq α] in
theorem completed (ok : ofRoots roots next = .ok pair) : walk next roots [] {} {} #[] false = some (.ok pair) := by
  unfold ofRoots at ok
  cases h : walk next roots [] {} {} #[] false <;> simp [h] at ok
  rw [ok]

end Vive.Analysis.Postorder
