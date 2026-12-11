-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Statement.Render

/-! VC-018. The C writer retains a location immediately before its
    statement when rendering conditional worker blocks. The target
    alternatives share the same table of referenced labels. -/
namespace ViveProofs.Diagnostics.Debug.Rendering
open Vive.C Statement

private theorem appendOut (s : Statement) (uses : Targets) (scope : Condition) (loc pre out : String) :
    write uses scope loc (pre ++ out) s = pre ++ write uses scope loc out s := by
  induction s generalizing scope loc out with
  | text code => simp [write,String.append_assoc]
  | jump name => simp [write,String.append_assoc]
  | mark name =>
    simp only [write]
    split <;> try rfl
    split <;> simp [String.append_assoc]
  | append l r ihl ihr => rw [write,write,ihl,ihr]
  | located site block ih =>
    simp only [write,String.append_assoc,ih]
    split <;> simp [String.append_assoc]
  | whenTarget test y ih => simp [write,String.append_assoc,ih]
  | target test y n l r => simp [write,String.append_assoc,l,r]

theorem extend (s : Statement) (uses : Targets) (scope : Condition) (loc out : String) :
    write uses scope loc out s = out ++ write uses scope loc "" s := by
  simpa [String.append_empty] using appendOut s uses scope loc out ""

/-- Select the body of a conditional target in the generated unit. -/
def pick (flags : String → Bool) : Statement → Statement
  | .target test y n => if flags test then pick flags y else pick flags n
  | s => s

/-- An occurrence of the complete marker and the block it annotates,
    rendered under the actual table of referenced labels. -/
def Displayed (uses : Targets) (marker : String) (block : Statement) (text : String) :=
  ∃ scope pre post, text = pre ++ "\n" ++ marker ++ "\n" ++ write uses scope marker "" block ++ post

variable {text : String}

theorem Displayed.append (h : Displayed uses marker block text) (tail : String) :
    Displayed uses marker block (text ++ tail) := by
  obtain ⟨scope,pre,post,rfl⟩ := h
  exact ⟨scope,pre,post++tail,String.append_assoc ..⟩

theorem Displayed.prepend (h : Displayed uses marker block text) (before : String) :
    Displayed uses marker block (before ++ text) := by
  obtain ⟨scope,pre,post,rfl⟩ := h
  exact ⟨scope,before++pre,post,by simp [String.append_assoc]⟩

theorem Displayed.write (h : Displayed uses marker block text) (scope : Condition) (loc : String) (s : Statement) :
    Displayed uses marker block (Statement.write uses scope loc text s) := by
  rw [extend]
  exact h.append _

theorem choice (chosen : pick flags s = .located marker block) (uses : Targets) (scope : Condition) (loc out : String) :
    Displayed uses marker block (write uses scope loc out s) := by
  induction s generalizing out scope with
  | located name body =>
    cases chosen
    have sub : Displayed uses marker block (write uses scope marker (out ++ "\n" ++ marker ++ "\n") block) :=
      ⟨scope,out,"",by rw [String.append_empty,extend]⟩
    simp only [write]
    split
    · exact sub
    · exact ((sub.append _).append _).append _
  | target test y n l r =>
    simp only [write]
    simp only [pick] at chosen
    split at chosen
    · exact (((l chosen _ _).append _).write _ _ _).append _
    · exact (r chosen _ _).append _
  | _ => cases chosen

private theorem continues (uses : Targets) (lines : List Statement) (out : String)
    (picked : pick flags s = .located marker block)
    (saw : Displayed uses marker block out ∨ s ∈ lines) :
    Displayed uses marker block
      (lines.foldl (fun text stmt => write uses .always "" (text ++ "\n") stmt) out) := by
  induction lines generalizing out with
  | nil => simpa using saw
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    cases saw with
    | inl prior => exact .inl ((prior.append _).write ..)
    | inr mem =>
      rcases List.mem_cons.mp mem with rfl|rest
      · exact .inl (choice picked ..)
      · exact .inr rest

theorem rendered (lines : List Statement) (mem : s ∈ lines) (picked : pick flags s = .located marker block) :
    Displayed (targets lines) marker block (renderLines lines) := by
  cases lines with
  | nil => contradiction
  | cons x xs =>
    apply continues (targets (x::xs)) xs _ picked
    rcases List.mem_cons.mp mem with rfl|rest
    · exact .inl (choice picked ..)
    · exact .inr rest

end ViveProofs.Diagnostics.Debug.Rendering
