-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Rules

/-! An enabled condition removes precisely the extra indentation of
    its body. Its shift is active through that interval and ends
    before the next sibling line. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Vive.Surface.Frame.Logical.Static (scope)

theorem Selected.condition (h : Selected codes path ts i (.condition b) first body) : ts[i+1]!.text ≠ "let" := by
  intro eq
  simpa [Header,eq] using h.header

theorem Selected.inside (h : Selected codes path ts i kind first body) (block : ts[i+1]!.text ≠ "let") (start : first ≤ j) (live : j < body.stop) :
    scope ts j (child ts i levels body test) = child ts i levels body test := by
  have begin := h.bounds.1
  obtain ⟨_,line | deep⟩ := (h.indented block).2.1.2.2 j start live
  · simp [scope,line,show j ≠ 0 by omega]
  · rw [scope]
    split
    · simp [child,Nat.not_le.mpr deep]
    · rfl

theorem Selected.aligned (h : Selected codes path ts i kind first body) (block : ts[i+1]!.text ≠ "let") :
    (anchor ts first (child ts i levels body test)).column = (anchor ts i levels).column := by
  have same := h.inside (test:=test) (levels:=levels) block (Nat.le_refl first) (h.indented block).bounds.1
  have deeper := (h.indented block).1.2.1
  have delta := (h.indented block).2.2
  change ts[first]!.column - removed ts first (child ts i levels body test) = ts[i]!.column - removed ts i levels
  rw [removed,same]
  change ts[first]!.column - (removed ts i levels + body.shift) = ts[i]!.column - removed ts i levels
  omega

theorem Selected.leaves (h : Selected codes path ts i kind first body) (block : ts[i+1]!.text ≠ "let") (live : body.stop+1 < ts.size) :
    scope ts body.stop (child ts i levels body test) = scope ts body.stop (scope ts i levels) := by
  have ending := (h.indented block).2.1.2.1
  have line : ts[body.stop-1]!.line ≠ ts[body.stop]!.line := fun eq => ending ⟨live,.inl eq⟩
  have col : ts[body.stop]!.column ≤ ts[i]!.column := Nat.le_of_not_lt fun deep => ending ⟨live,.inr deep⟩
  simp [scope,line,child,col]

end ViveProofs.Parser.Layout.Static
