-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Maps.Publication

/-! Header recognition checks source spelling before resolving
    names against the layout sets in the linked program. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core.Syntax (MapHeader)
open Header (Name)

local instance nameDecision : Decidable (Name s) :=
  decidable_of_iff (Vive.Identifier.valid s true) (Grammar.Lexical.name_iff s true)

private def marked : List String → Prop
  | [p,q] => Name p ∧ Name q
  | _ => False

private instance : Decidable (marked ws) := by
  unfold marked; split <;> infer_instance

theorem operand_iff : Operand s ↔ Name s ∨ marked (s.splitOn ":") := by
  constructor
  · intro h; cases h with
    | raw ok => exact .inl ok
    | qualified a b => rw [divided a b]; exact .inr ⟨a,b⟩
  · rintro (raw | tag)
    · exact .raw raw
    · unfold marked at tag
      split at tag
      · rename_i p q e
        rw [(colon_iff.mp e).1]
        exact .qualified tag.1 tag.2
      · contradiction

instance : Decidable (Operand s) :=
  decidable_of_iff (Name s ∨ marked (s.splitOn ":")) operand_iff.symm

instance : Decidable (Shape ws) := by
  cases e : MapHeader.parse ws with
  | error _ => exact .isFalse (fun ⟨_,form,_⟩ => by rw [header_iff.mpr form] at e; cases e)
  | ok x =>
    apply decidable_of_iff (ValidTemplate x.name ∧ Operand x.src ∧ Operand x.dst)
    refine ⟨fun h => ⟨x,header_iff.mp e,h⟩,?_⟩
    rintro ⟨_,form,ok⟩
    rw [header_iff.mpr form] at e
    cases e; exact ok

def Start (ws : List String) := ∃ hidden args, ws = Vive.Source.sourceHeader (start hidden args) ∧ Shape args

private def pattern : List String → Prop
  | "pub"::"map"::args => Shape args
  | "map"::args => Shape args
  | _ => False

private theorem pattern_iff : pattern ws ↔ Start ws := by
  constructor
  · unfold pattern; split
    · exact fun h => ⟨false,_,rfl,h⟩
    · exact fun h => ⟨true,_,rfl,h⟩
    · intro h; contradiction
  · rintro ⟨hidden,args,rfl,h⟩; cases hidden <;> exact h

instance : Decidable (Start ws) := by
  letI : Decidable (pattern ws) := by unfold pattern; split <;> infer_instance
  exact decidable_of_iff (pattern ws) pattern_iff

end ViveProofs.CoreSyntax.Physical.Maps
