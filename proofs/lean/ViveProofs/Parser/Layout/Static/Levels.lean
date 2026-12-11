-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Rules

/-! An enabled condition removes precisely the extra indentation of
    its body. Its shift is active through that interval and ends
    before the next sibling line. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Vive.Surface.Frame.Logical.Static (scope)

theorem Selected.condition (h : Selected codes path ts i (.condition b) first body) : Frame.FamilyDirective.operation ts i ≠ "let" := by
  intro eq
  simpa [Header,eq] using h.header

theorem Selected.inside (h : Selected codes path ts i kind first body) (block : Frame.FamilyDirective.operation ts i ≠ "let") (start : first ≤ j) (live : j < body.stop) :
    scope j (child ts i levels body test) = child ts i levels body test := by
  simp [scope,child,Nat.not_le.mpr live]

theorem Selected.aligned (h : Selected codes path ts i kind first body) (block : Frame.FamilyDirective.operation ts i ≠ "let") :
    (anchor ts first (child ts i levels body test)).column = (anchor ts i levels).column := by
  have same := h.inside (test:=test) (levels:=levels) block (Nat.le_refl first) (h.indented block).bounds.1
  have deeper := (h.indented block).1.2.1
  have delta := (h.indented block).2.2
  change ts[first]!.column - removed ts first (child ts i levels body test) = ts[i]!.column - removed ts i levels
  rw [removed,same]
  change ts[first]!.column - (removed ts i levels + body.shift) = ts[i]!.column - removed ts i levels
  omega

theorem Selected.leaves (h : Selected codes path ts i kind first body) (block : Frame.FamilyDirective.operation ts i ≠ "let") (live : body.stop+1 < ts.size) :
    scope body.stop (child ts i levels body test) = scope body.stop (scope i levels) := by
  simp [scope,child]

end ViveProofs.Parser.Layout.Static
