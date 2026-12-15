-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Keys.Generation

/-! The structural traversal forms and the exact worker transformations. -/
namespace ViveProofs.Diagnostics.KeySources
open Vive.Core

open Keys

abbrev Request := Kind × Ty

abbrev Naming := Kind → Ty → String

inductive Derived (records : List Record) (name : Naming) :
    Request → Proc → Prop where
  | owned (kind read ty) (borrowed : kind.borrowed? ty = some read) :
      Derived records name (kind,ty) (Keys.owned kind read ty name)
  | pipeline (ty) : Derived records name (.hashRef,ty) (Keys.pipeline ty name)
  | integer (kind ty) (leaf : integerLeaf ty) :
      Derived records name (kind,ty) (integerTraversal kind ty name)
  | record (kind sym ts) (found : records.find? (·.name == sym) = some r) :
      Derived records name (kind,.named sym ts) (recordTraversal kind r ts name)
  | owner (kind) : Derived records name (kind,.owner) (ownerTraversal kind name)

theorem Derived.name {r : Request} (d : Derived rs symbol r proc) :
    proc.name = symbol r.1 r.2 := by
  cases d with
  | owner | owned | integer | pipeline => rfl
  | record _ _ _ hit =>
    have sym := List.find?_some hit
    simp only [beq_iff_eq] at sym
    rw [←sym]
    rfl

end ViveProofs.Diagnostics.KeySources
