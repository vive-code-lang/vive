-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Written
import ViveProofs.Text.Prefix
import ViveProofs.Text.Suffix
import ViveProofs.CoreSyntax.Ebnf.Slots
import ViveProofs.CoreSyntax.Ebnf.Nominal.Shapes
import ViveProofs.CoreSyntax.Physical.Nominal.Header
import ViveProofs.CoreSyntax.Physical.Nominal.Attributes
import ViveProofs.CoreSyntax.Physical.Nominal.Fields

/-! Declaration names, typed slots and primitive attributes
    occupy whole physical words in the storage grammar. -/
namespace ViveProofs.CoreSyntax.Ebnf.Nominal
open Grammar (Supplies)
open Grammar.Rule (ref many)
open Physical.Nominal (NameForm Slots)

structure Rules (g : Grammar.Rules) : Prop where
  forms : Supplies g shapes
  fields : Supplies g slots
  types : Supplies g constructors
  nums : Numbers g

open Vive.Source (memberName)
open Grammar

theorem memberWord (n : Header.Name (memberName w)) : Written g (.token "CORE-NAME") [w] :=
  Written.one (.token ((Lexical.physical_iff w).mpr (Lexical.physical_member n)))

theorem declared (h : NameForm raw n params) : Written g generic [raw] :=
  Written.generic (.inr ⟨_,h.1⟩)

theorem concrete (h : NameForm raw n []) : Written g symbol [raw] := by
  obtain ⟨⟨_,args,ps,app,all,roles⟩,valid,_⟩ := h
  have none : ps = [] := List.map_eq_nil_iff.mp roles.1.symm
  subst ps
  cases all
  rcases app.spelling with text | ⟨_,_,_,bad,_⟩
  · apply Written.small
    rw [text]
    exact Packed.symbol valid
  · contradiction

namespace Rules

theorem typ (r : Rules g) (h : Types.Denotes scope ps word ty) : Written g storageType [word] := by
  obtain ⟨_,parsed,_⟩ := h
  exact Written.small (source_type r.types r.nums parsed)

theorem slot (r : Rules g) (h : Resolved.TypedSlot scope params loc word s) : Written g typed [word] :=
  Written.small (typed_slot r.fields r.types r.nums scope ((Resolved.slot_iff _).mpr h))

theorem payload (r : Rules g) (h : Slots scope params loc ws ss) : Written g (many typed) ws :=
  Written.many (fun _ m => let ⟨_,_,it⟩ := h.left m; r.slot it)

end Rules
end ViveProofs.CoreSyntax.Ebnf.Nominal
