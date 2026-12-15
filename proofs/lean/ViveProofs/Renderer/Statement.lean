-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Debug.Rendering

/-! Render C statement fragments in one function's branch-target
    environment, retaining the source of each concatenated fragment. -/
namespace ViveProofs.Renderer.Statement
open Vive.C (Statement)
open Vive.C.Statement (write Targets)
open Diagnostics.Debug.Rendering (extend)

def plain (uses : Targets) (s : Statement) := write uses .always "" "" s

@[simp] theorem text (uses : Targets) (s : String) : plain uses (.text s) = s := by
  simp [plain,write,Vive.C.Statement.continueAt,show "".isEmpty = true from rfl]

@[simp] theorem jump (uses : Targets) (s : String) : plain uses (.jump s) = "goto " ++ s ++ ";" := by
  simp [plain,write]

@[simp] theorem append (uses : Targets) (s t : Statement) :
    plain uses (s++t) = plain uses s ++ plain uses t := by
  unfold plain
  change write uses .always "" (write uses .always "" "" s) t = _
  rw [extend t]

@[simp] theorem append_text (uses : Targets) (s : Statement) (t : String) :
    plain uses (s++t) = plain uses s ++ t := by
  change plain uses (s++Vive.C.Statement.text t) = _
  simp

@[simp] theorem text_append (uses : Targets) (s : String) (t : Statement) :
    plain uses (s++t) = s ++ plain uses t := by
  change plain uses (Vive.C.Statement.text s++t) = _
  simp

private theorem join_cons (sep : String) (x y : Statement) (xs : List Statement) :
    Vive.C.Statement.join sep (x::y::xs) = x ++ sep ++ Vive.C.Statement.join sep (y::xs) := by
  unfold Vive.C.Statement.join
  rw [List.reverse_cons]
  generalize h : (y::xs).reverse = ys
  cases ys with
  | nil => simp at h
  | cons last tail => simp

/-- Any associative reading of a statement sees the original order.
    Both target collection and writing associate by definition, at
    every scope, source location and starting state. -/
theorem join_fold (sep : String) (read : Statement → α)
    (assoc : ∀ x y z : Statement, read (x ++ sep ++ (y ++ sep ++ z)) = read ((x ++ sep ++ y) ++ sep ++ z))
    (x : Statement) (xs : List Statement) :
    read (Vive.C.Statement.join sep (x::xs)) = read (xs.foldl (fun a b => a ++ sep ++ b) x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [join_cons,List.foldl_cons,← ih]
    cases ys with
    | nil => rfl
    | cons z zs => rw [join_cons,join_cons,assoc]

private theorem combine (uses : Targets) (sep : String) (head : Statement) (tail : List Statement) :
    plain uses (tail.foldl (fun a b => a ++ sep ++ b) head) =
      String.intercalate.go (plain uses head) sep (tail.map (plain uses)) := by
  induction tail generalizing head with
  | nil => rfl
  | cons x xs ih => simp [String.intercalate.go,ih]

theorem join (uses : Targets) (sep : String) (rows : List Statement) :
    plain uses (Vive.C.Statement.join sep rows) = String.intercalate sep (rows.map (plain uses)) := by
  cases rows with
  | nil => exact text _ _
  | cons a tail =>
    rw [join_fold sep (plain uses) (by intros; rfl)]
    exact combine uses sep a tail

end ViveProofs.Renderer.Statement
