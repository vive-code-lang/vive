-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.History.Bits

namespace ViveProofs.Scheduling.Admission.Dynamic.Enumeration
open Vive.Core Reference

open Dynamic.History (pack unfold_pack)

/-- A finite prefix tree covering all choice streams. The
    payload predicate is required at each terminal prefix. -/
inductive Covers (ok : List Bool → Prop) : List Bool → Prop where
  | done (h : ok pre) : Covers ok pre
  | fork (no : Covers ok (pre ++ [false])) (yes : Covers ok (pre ++ [true])) : Covers ok pre

variable {ok more : List Bool → Prop}

theorem Covers.mono (f : ∀ xs, ok xs → more xs) (tree : Covers ok pre) : Covers more pre := by
  induction tree with
  | done h => exact .done (f _ h)
  | fork _ _ il ir => exact .fork il ir

theorem Covers.hit (h : Covers ok pre) (b : Bits) :
    ∃ xs r, b = pack xs r ∧ ok (pre ++ xs) := by
  induction h generalizing b with
  | done yes => exact ⟨[],b,rfl,by simpa⟩
  | fork _ _ il ir =>
    cases bit : b 0
    · obtain ⟨xs,r,tail,h⟩ := il b.tail
      exact ⟨false::xs,r,unfold_pack.mpr ⟨bit,tail⟩,by simpa using h⟩
    · obtain ⟨xs,r,tail,h⟩ := ir b.tail
      exact ⟨true::xs,r,unfold_pack.mpr ⟨bit,tail⟩,by simpa using h⟩

private abbrev Missing (pred : List Bool → Prop) := {xs // ¬ Covers pred xs}

private theorem another (s : Missing ok) : ∃ bit, ¬Covers ok (s.val ++ [bit]) := by
  by_cases left : Covers ok (s.val ++ [false])
  · exact ⟨true,fun right => s.property (.fork left right)⟩
  · exact ⟨false,left⟩

private noncomputable def proceed (s : Missing ok) : Missing ok := ⟨s.val ++ [(another s).choose],(another s).choose_spec⟩

private noncomputable def escaping (s : Missing ok) : Bits
  | 0 => (another s).choose
  | i+1 => escaping (proceed s) i

private theorem avoids (s : Missing ok) (eq : escaping s = pack xs tail) : ¬ok (s.val ++ xs) := by
  induction xs generalizing s with
  | nil => simp only [List.append_nil]; exact fun yes => s.property (.done yes)
  | cons b xs ih =>
    obtain ⟨bit,eq⟩ := unfold_pack.mp eq
    have chosen : (another s).choose = b := bit
    have more := ih (proceed s) eq
    simpa [proceed,chosen] using more

/-- If every infinite stream encounters a terminal prefix,
    a finite binary tree already covers them all. -/
theorem compact : Covers ok [] ↔ ∀ b : Bits, ∃ xs r, b = pack xs r ∧ ok xs := by
  constructor
  · exact fun tree b => tree.hit b
  · intro all
    apply Classical.byContradiction
    intro miss
    let s : Missing ok := ⟨[],miss⟩
    obtain ⟨_,_,eq,done⟩ := all (escaping s)
    exact avoids s eq done

end ViveProofs.Scheduling.Admission.Dynamic.Enumeration
