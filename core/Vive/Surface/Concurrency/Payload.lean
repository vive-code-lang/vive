-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Types

namespace Vive.Surface.Concurrency
open Lean.Order

/-! Layout validation orders by-value declarations before this reader runs.
    In the logical fixed point, a positive classification requires a finite
    derivation through the declared fields. -/

namespace Payload

scoped instance : PartialOrder Bool := inferInstanceAs (PartialOrder (FlatOrder false))
noncomputable scoped instance : CCPO Bool := inferInstanceAs (CCPO (FlatOrder false))

private theorem extends_iff {a b : Bool} : a ⊑ b ↔ (a → b) := by
  change FlatOrder.rel (b := false) a b ↔ _
  constructor
  · intro h
    cases h <;> simp
  · intro h
    cases a
    · exact .bot
    · rw [h rfl]; exact .refl

/-- One layer of payload classification. A record has fields, and all
    alternatives of an outcome must permit copying their payloads. -/
@[inline] def layer (types : TypeEnv) (child : Ty → Bool) (ty : Ty) : Bool :=
  !types.ownerTypes.contains ty.spelling && (types.isScalar ty ||
    (types.isRecord ty && !(types.fields ty).isEmpty &&
      (types.fields ty).all fun field => child field.2) ||
    (types.isOutcome ty &&
      (types.alternatives ty).all fun ctor => ctor.2.all child))

theorem mono (types : TypeEnv) : monotone (layer types) := by
  intro f g h t
  apply extends_iff.mpr
  simp only [layer,Bool.and_eq_true,Bool.or_eq_true,Array.all_eq_true]
  rintro ⟨free,(scalar|⟨record,fs⟩)|⟨variant,vs⟩⟩
  · exact ⟨free,.inl (.inl scalar)⟩
  · exact ⟨free,.inl (.inr ⟨record,fun x hx => extends_iff.mp (h _) (fs x hx)⟩)⟩
  · exact ⟨free,.inr ⟨variant,fun x hx t ht => extends_iff.mp (h _) (vs x hx t ht)⟩⟩

end Payload

open scoped Payload

/-- Only carrier words are copied into a task frame. -/
def copyable (types : TypeEnv) (ty : Ty) : Bool :=
  Payload.layer types (copyable types) ty
partial_fixpoint monotonicity by exact Payload.mono types

def readonly : Ty → Bool
  | .view .bytes | .view .words => true
  | _ => false

def parentResult (types : TypeEnv) : Ty → Bool
  | .result ok err => copyable types ok && (types.domain err).any fun d => d.lower == 0 && d.upper == 0
  | _ => false

end Vive.Surface.Concurrency
