-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Edges
import ViveProofs.CoreSyntax.Ebnf.View
import ViveProofs.Grammar.Shapes

/-! Connect complete Core instructions to the corresponding alternatives
    in the reference. The reference uses ordinary names for operands
    and destinations, before compiler-generated names are introduced. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rules Rule Supplies)
open Grammar.Rule (ref token literal)
open Vive.Core.Check (Continuation)
local infixr:60 " ⋅ " => Rule.seq

private abbrev name := token "NAME"
private abbrev step := ref "primitive" ⋅ Rule.optional (ref "edges")
private abbrev views := literal "views" ⋅ name ⋅ ref "view-program"
private abbrev jump := literal "jump" ⋅ name
private abbrev branch := literal "branch" ⋅ name ⋅ name
private abbrev trap := literal "fault"
private abbrev ret := literal "return" ⋅ Rule.alt (literal "ok") (literal "err")

def instructions : Rules := [("primitive",views),("primitive",ref "system-op"),("primitive",ref "library-op"),("instruction",step),
  ("instruction",jump),("instruction",branch),("instruction",ret),("instruction",trap)]

private theorem word (s : String) : Accepts g (literal s) [s] := literal_iff.mpr rfl

private theorem id_ (ok : Header.Name n) : Accepts g name [n] := name_iff.mpr ⟨_,rfl,ok⟩

theorem control_included (forms : Supplies g instructions)
    (src : Decode.Control (fun text _ => Header.Name text) ws ins) :
    Accepts g (ref "instruction") ws := by
  cases src with
  | ok => exact forms "instruction" ret (by simp [instructions]) vocabulary (.seq (word _) (.left (word _)))
  | err => exact forms "instruction" ret (by simp [instructions]) vocabulary (.seq (word _) (.right (word _)))
  | fault => exact forms "instruction" trap (by simp [instructions]) vocabulary (word _)
  | jump ok =>
    exact forms "instruction" jump (by simp [instructions]) vocabulary (.seq (word _) (id_ ok))
  | branch l r =>
    exact forms "instruction" branch (by simp [instructions]) vocabulary (.seq (word _) (.seq (id_ l) (id_ r)))

theorem primitive_included (forms : Supplies g instructions) (links : Edges g) (edge : Continuation)
    (op : Accepts g (ref "primitive") opWords) (targets : edge = .next ∨ Named true edge) :
    Accepts g (ref "instruction") (opWords ++ edge.words) := by
  apply forms "instruction" step (by simp [instructions]) vocabulary
  refine .seq op ?_
  rcases targets with rfl | named
  · exact .absent
  · exact .present ((edges_iff links).mpr ⟨edge,Call.continuation_iff.mpr rfl,named⟩)

theorem view_included (forms : Supplies g instructions) (links : Edges g) (tree : Tree g args)
    (slot : Header.Name owner) (targets : edge = .next ∨ Named true edge) :
    Accepts g (ref "instruction") (("views" :: owner :: args) ++ edge.words) := by
  refine primitive_included forms links _ ?_ targets
  exact forms "primitive" views (by simp [instructions]) vocabulary (.seq (word _) (.seq (id_ slot) tree))

theorem resolved_view_included (forms : Supplies g instructions) (links : Edges g) (syntax_ : Views g)
    (cut : Cut Decode.operand line.words ("views" :: owner :: args) edge.words) (source : line.literalTable = none)
    (slot : Header.Name owner) (targets : edge = .next ∨ Named true edge)
    (accepted : Vive.Core.Check.resolveLine p s labels size pc line none = .ok ins) :
    Accepts g (ref "instruction") line.words := by
  obtain ⟨_,_,_,tree,_⟩ := (view_instruction_iff cut source).mp accepted
  rw [cut.source]
  exact view_included forms links (syntax_.derive tree) slot targets

end ViveProofs.CoreSyntax.Ebnf
