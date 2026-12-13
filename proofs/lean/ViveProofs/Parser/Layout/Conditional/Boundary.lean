-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Conditional

/-! The delimiter of an inline conditional is the first eligible
    word after its opening token at outer depth. Each nested 'if'
    raises the depth until its matching 'else'. -/
namespace ViveProofs.Parser.Layout.Conditional
open Vive.Surface
open Vive.Surface.Frame.Logical.Conditional (nesting followsValue seek boundary)

def depth (ts : Array Token) : Nat → Nat
  | 0 | 1 => 0
  | n+2 =>
    let open_ := depth ts (n+1)
    if ts[n+1]!.text = "if" then open_+1 else if ts[n+1]!.text = "else" then open_-1 else open_

private theorem next_depth (pos : 0 < i) : depth ts (i+1) = nesting (depth ts i) ts[i]!.text := by
  cases i with
  | zero => omega
  | succ k => simp [depth,nesting]

def Eligible (ts : Array Token) (words : List String) (i : Nat) :=
  depth ts i = 0 ∧ ts[i]!.text ≠ "if" ∧ ts[i]!.text ∈ words ∧ followsValue ts i = true

def Clear (ts : Array Token) (words : List String) (a b : Nat) := ∀ j, a ≤ j → j < b → ¬ Eligible ts words j

def First (ts : Array Token) (words : List String) (a i : Nat) :=
  a ≤ i ∧ i < ts.size ∧ Eligible ts words i ∧ Clear ts words a i

def Search (ts : Array Token) (words : List String) (i : Nat) : Option Nat → Prop
  | none => Clear ts words i ts.size
  | some k => First ts words i k

theorem First.unique (a : First ts words start i) (b : First ts words start j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact (b.2.2.2 i a.1 lt a.2.2.1).elim
  · exact eq
  · exact (a.2.2.2 j b.1 gt b.2.2.1).elim

theorem Search.unique (a : Search ts words i x) (b : Search ts words i y) : x = y := by
  cases x <;> cases y
  · rfl
  · exact (a _ b.1 b.2.1 b.2.2.1).elim
  · exact (b _ a.1 a.2.1 a.2.2.1).elim
  · exact congrArg some (First.unique a b)

private theorem Clear.step (before : ¬Eligible ts words i) (tail : Clear ts words (i+1) j) : Clear ts words i j := by
  intro k lo hi
  by_cases first : k = i
  · rwa [first]
  · exact tail k (by omega) hi

private theorem Search.step (before : ¬Eligible ts words i) (tail : Search ts words (i+1) k) : Search ts words i k := by
  cases k with
  | none => exact Clear.step before tail
  | some j =>
    obtain ⟨lo,hi,hit,clear⟩ := tail
    exact ⟨by omega,hi,hit,Clear.step before clear⟩

private theorem searched (ts : Array Token) (words) (i) (start : 0 < i) :
    Search ts words i (seek ts words i (depth ts i)) := by
  rw [seek]
  by_cases live : i < ts.size
  · simp only [dif_pos live]
    have ok : (depth ts i == 0 && ts[i].text != "if" && words.contains ts[i].text && followsValue ts i) ↔ Eligible ts words i := by
      simp [Eligible,getElem!_pos ts i live,and_assoc]
    by_cases found : Eligible ts words i
    · rw [if_pos (ok.mpr found)]
      exact ⟨Nat.le_refl _,live,found,by intro j lo hi; omega⟩
    · rw [if_neg (mt ok.mp found),←getElem!_pos ts i live,←next_depth start]
      exact Search.step found (searched ts words (i+1) (by omega))
  · rw [dif_neg live]
    intro j low high
    omega
termination_by ts.size - i

theorem boundary_iff : boundary ts words = k ↔ Search ts words 1 k :=
  ⟨fun eq => eq ▸ searched ts words 1 (by omega),fun trace => (searched ts words 1 (by omega)).unique trace⟩

theorem boundary_some : boundary ts words = some k ↔ First ts words 1 k := boundary_iff

theorem boundary_none : boundary ts words = none ↔ Clear ts words 1 ts.size := boundary_iff

end ViveProofs.Parser.Layout.Conditional
