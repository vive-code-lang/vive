-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Numbers
import ViveProofs.CoreSyntax.Types.Spelling

/-! Constructor forms supplied by the maintained storage-type production.
    The SYMBOL alternative also covers builtin identifiers and constructors.
    Array counts and range endpoints have independent numeric forms. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rules Rule Supplies)
open Grammar.Rule (literal token ref)
open Types (applied)
local infixl:60 " ⋅ " => Rule.seq

abbrev storageType := ref "storage-type"
private abbrev comma := literal ","
private abbrev bound := ref "signed-bound"
private abbrev reprType := ref "integer-type"
private abbrev arguments := storageType ⋅ Rule.many (comma ⋅ storageType)
private abbrev named := token "SYMBOL" ⋅ Rule.optional (literal "<" ⋅ arguments ⋅ literal ">")
private abbrev counted := literal "array<" ⋅ storageType ⋅ comma ⋅ token "NAT" ⋅ literal ">"
private abbrev dotted := literal "slice." ⋅ storageType
private abbrev interval := literal "range<" ⋅ bound ⋅ comma ⋅ bound ⋅ Rule.optional (comma ⋅ reprType) ⋅ literal ">"

def constructors : Rules := [("storage-type",named), ("storage-type",counted), ("storage-type",interval),
  ("storage-type",reprType), ("storage-type",dotted)]

theorem dotted_type (rules : Supplies g constructors) (child : Packed g storageType s) :
    Packed g storageType ("slice." ++ s) :=
  ((Packed.lit "slice.").seq child).grant (rules "storage-type" dotted (by simp [constructors]))

theorem named_type (rules : Supplies g constructors) (head : Header.Symbol n)
    (all : ∀ s ∈ args, Packed g storageType s) : Packed g storageType (applied n args) := by
  apply Packed.grant (link := rules "storage-type" named (by simp [constructors]))
  have h := Packed.symbol (g := g) head
  by_cases empty : args = []
  · subst args
    have s : Packed g named (n ++ "") := h.seq Packed.absent
    simpa [applied] using s
  · have inside := Packed.list "," empty all
    have full := ((Packed.lit "<").seq inside).seq (Packed.lit ">")
    simpa [applied,empty,String.append_assoc] using h.seq full.present

theorem array_type (rules : Supplies g constructors) (elem : Packed g storageType el)
    (size : Text.Natural count n) : Packed g storageType ("array<" ++ el ++ "," ++ count ++ ">") := by
  apply Packed.grant (link := rules "storage-type" counted (by simp [constructors]))
  have first := ((Packed.lit "array<").seq elem).seq (Packed.lit ",")
  exact (first.seq (Packed.num size)).seq (Packed.lit ">")

theorem integer_type (rules : Supplies g constructors) (numbers : Numbers g) (r : Vive.Core.IntRep) :
    Packed g storageType r.spelling :=
  (numbers.spelling r).grant (rules "storage-type" reprType (by simp [constructors]))

private theorem range_prefix (numbers : Numbers g) (l : Text.Signed lo a) (r : Text.Signed hi b) :
    Packed g (literal "range<" ⋅ bound ⋅ comma ⋅ bound) ("range<" ++ lo ++ "," ++ hi) := by
  have lower := numbers.bound_iff.mpr ⟨_,l⟩
  have upper := numbers.bound_iff.mpr ⟨_,r⟩
  exact (((Packed.lit "range<").seq lower).seq (Packed.lit ",")).seq upper

theorem inferred_type (rules : Supplies g constructors) (numbers : Numbers g) (l : Text.Signed lo a) (r : Text.Signed hi b) :
    Packed g storageType ("range<" ++ lo ++ "," ++ hi ++ ">") := by
  apply Packed.grant (link := rules "storage-type" interval (by simp [constructors]))
  simpa using ((range_prefix numbers l r).seq (Packed.absent (t := comma ⋅ reprType))).seq (Packed.lit ">")

theorem interval_type (rules : Supplies g constructors) (numbers : Numbers g) (l : Text.Signed lo a)
    (r : Text.Signed hi b) (rep : Vive.Core.IntRep) :
    Packed g storageType ("range<" ++ lo ++ "," ++ hi ++ "," ++ rep.spelling ++ ">") := by
  apply Packed.grant (link := rules "storage-type" interval (by simp [constructors]))
  have explicit := (Packed.lit ",").seq (numbers.spelling rep)
  simpa [String.append_assoc] using ((range_prefix numbers l r).seq explicit.present).seq (Packed.lit ">")

end ViveProofs.CoreSyntax.Ebnf
