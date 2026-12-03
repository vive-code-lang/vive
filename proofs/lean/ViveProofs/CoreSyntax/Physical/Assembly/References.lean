-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Assembly
import ViveProofs.CoreSyntax.Physical.Assembly.Marker

/-! Operand names retain template line order. Every occurrence is
    spelled by one complete reference inside a single instruction. -/
namespace ViveProofs.CoreSyntax.Physical.Assembly
open Vive.Core.Assembly (Variant operands?)

inductive References : List String → List String → Prop
  | empty : References [] []
  | line (scan : Template text.toList names) (tail : References xs ns) : References (text::xs) (names++ns)

private theorem flat (src : List String) : src.flatMapM (fun s => operands? s.toList) = some names ↔ References src names := by
  induction src generalizing names with
  | nil =>
    constructor
    · intro h; cases h; exact .empty
    · intro h; cases h; rfl
  | cons text xs ih =>
    simp [List.flatMapM_cons,Option.bind_eq_some,template_iff,ih]
    constructor
    · rintro ⟨_,a,_,b,e⟩
      cases e; exact .line a (ih.mp b)
    · intro h
      cases h with | line a b => exact ⟨_,a,_,ih.mpr b,rfl⟩

theorem references_iff : Variant.references? v = some names ↔ References v.instructions.toList names := flat _

theorem References.written (refs : References src ns) (mem : name ∈ ns) :
    ∃ line ∈ src, Written name line.toList := by
  induction refs with
  | empty => cases mem
  | line scan _ ih =>
    rcases List.mem_append.mp mem with a | b
    · exact ⟨_,by simp,scan.written a⟩
    · obtain ⟨s,m,found⟩ := ih b
      exact ⟨s,by simp [m],found⟩

theorem References.line_valid {line : String} (refs : References src ns) (mem : line ∈ src) : ∃ names, Template line.toList names := by
  induction refs with
  | empty => cases mem
  | line scan _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,scan⟩
    · exact ih tail

end ViveProofs.CoreSyntax.Physical.Assembly
