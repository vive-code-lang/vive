-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Target.Reader
import ViveProofs.Text.Prefix

/-! The stack interpreter for conditional source agrees with the
    compositional semantics of a balanced directive tree. This
    covers nesting and both assignments of the target macros. -/
namespace ViveProofs.Renderer.Target
open Vive.C.Scalar.Preprocessor
open Vive.C.Scalar.Header (preprocessing)
variable {fast : Bool} {stack : List Bool} {acc tail : List String}

private theorem chooses (d : Directive) : condition fast d.line = some (d.takes fast) := by
  cases d <;> rfl

private theorem ordinary (s : String) (p : s.startsWith "#" = false) : condition fast s = none := by
  unfold condition
  cases opening s with
  | none => rfl
  | some d =>
    have begins : ∀ d : Directive, d.line.startsWith "#" := by
      intro d
      rw [Text.startsWith_iff]
      exact ⟨d.line.toList.tail, by cases d <;> rfl⟩
    have start := begins d
    rw [d.property,p] at start
    cases start

private theorem line (s : String) (p : s.startsWith "#" = false) :
    preprocessing (condition fast) stack acc (s :: tail) =
      preprocessing (condition fast) stack (if stack.all id then s :: acc else acc) tail := by
  have noElse : s ≠ "#else" := by
    intro eq
    have hit : s.startsWith "#" := (Text.startsWith_iff ..).mpr ⟨"else".toList, by rw [eq];rfl⟩
    exact Bool.noConfusion (p.symm.trans hit)
  have noEnd : s ≠ "#endif" := by
    intro eq
    have hit : s.startsWith "#" := (Text.startsWith_iff ..).mpr ⟨"endif".toList, by rw [eq];rfl⟩
    exact Bool.noConfusion (p.symm.trans hit)
  simp [preprocessing,ordinary s p,noElse,noEnd,p,guard]

private theorem push (d : Directive) : preprocessing (condition fast) stack acc (d.line :: tail) =
    preprocessing (condition fast) (d.takes fast :: stack) acc tail := by
  simp [preprocessing,chooses]

private theorem flip (b : Bool) : preprocessing (condition fast) (b :: stack) acc ("#else" :: tail) =
    preprocessing (condition fast) ((!b) :: stack) acc tail := by
  have none_ : condition fast "#else" = none := rfl
  simp [preprocessing,none_]

private theorem pop (b : Bool) : preprocessing (condition fast) (b :: stack) acc ("#endif" :: tail) =
    preprocessing (condition fast) stack acc tail := by
  have none_ : condition fast "#endif" = none := rfl
  simp [preprocessing,none_]

private def store (stack : List Bool) (lines acc : List String) :=
  if stack.all id then lines.reverse ++ acc else acc

private theorem through (t : Tree) :
    preprocessing (condition fast) stack acc (t.lines ++ tail) =
      preprocessing (condition fast) stack (store stack (t.active fast) acc) tail := by
  induction t generalizing stack acc tail with
  | empty => simp [Tree.lines,Tree.active,store]
  | line s p => simpa [Tree.lines,Tree.active,store] using line s p
  | append a b ih ih' =>
    rw [Tree.lines,List.append_assoc,ih,ih',Tree.active]
    cases st : stack.all id <;> simp [store,st,List.append_assoc]
  | when d a ih =>
    simp only [Tree.lines,List.cons_append,List.append_assoc,List.nil_append,push,ih,pop,Tree.active]
    cases d.takes fast <;> cases st : stack.all id <;> simp [store,st]
  | alternative enabled _ _ _ _ _ _ => contradiction
  | choice d a b ih ih' =>
    simp only [Tree.lines,List.cons_append,List.append_assoc,List.nil_append,push,ih,flip,ih',pop,Tree.active]
    cases d.takes fast <;> cases st : stack.all id <;> simp [store,st]

theorem evaluates (tree : Tree) :
    preprocessing (condition fast) [] [] tree.lines = some (String.intercalate "\n" (tree.active fast)) := by
  simpa [preprocessing,store] using through (stack := []) (acc := []) (tail := []) (fast := fast) tree

end ViveProofs.Renderer.Target

