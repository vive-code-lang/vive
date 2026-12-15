-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.CaseFields
import Vive.Core.ScopedRecords
import Vive.Core.Typing.Type
import Vive.Identifier.Distinct

/-! Slot and field types depend on the record catalogue and type parameters. -/
namespace Vive.Core.Typing

attribute [local instance] decideDistinct

/-- Require the selected entry to exist and satisfy the predicate. -/
def Found (o : Option α) (P : α → Prop) : Prop := ∃ a, o = some a ∧ P a

instance {P : α → Prop} [DecidablePred P] : Decidable (Found o P) :=
  match o with
  | none => isFalse (by simp [Found])
  | some a => decidable_of_iff (P a) (by simp [Found])

def SlotType (rs : List Record) (params : List String) : Ty → Prop
  | .host (.record n) | .host (.slice (.record n)) => Found (findDecl? rs Record.name n) (·.isHostView = true)
  | .host .text | .host (.slice .text) | .span | .bytes | .mutbytes | .packedBytes .. | .slice .bytes => True
  | .ref t | .slice t | .view _ t => Formed (findDecl? rs Record.name) params false t
  | t => Formed (findDecl? rs Record.name) params true t

instance : Decidable (SlotType rs ps t) := by unfold SlotType; split <;> infer_instance

/-- An anchored product can store immutable views. An ordinary field or
    parameter cannot contain a view whose issuing frame may have ended. -/
def FieldType (rs : List Record) (r : Record) (f : Field) : Prop :=
  let paired := r.pairedFields.any fun (a,b) => f.name == a || f.name == b
  let position := r.anchorField.isSome || paired || r.sameRootField rs f
  if r.isHostView then
    (f.ty matches .word | .boolean | .host _) ∧ SlotType rs r.params f.ty
  else if r.anchor.isSome && (f.ty matches .bytes | .ref _ | .slice _) then SlotType rs r.params f.ty
  else Formed (findDecl? rs Record.name) r.params (position || (r.anchor.isSome && !r.cases.isEmpty)) f.ty ∧
    (r.anchor.isSome ∧ !r.cases.isEmpty ∧ (f.ty.scopedRoots? rs).isSome → f.ty.scopeRoot? rs = r.anchor)

instance : Decidable (FieldType rs r f) := by unfold FieldType; infer_instance

/-- Distinct case tags partition the flattened payload fields. -/
abbrev CaseShape (r : Record) :=
  r.cases.isEmpty ∨ ((r.cases.map Prod.fst).Nodup ∧ (r.cases.map Prod.snd).sum = r.fields.length)

instance (r : Record) : Decidable (CaseShape r) := by
  unfold CaseShape
  rw [← r.payloadCount_eq]
  infer_instance

def Nominal (rs : List Record) (r : Record) : Prop :=
  r.params.Nodup ∧ (r.fields.map (·.name)).Nodup ∧
  CaseShape r ∧ ∀ f ∈ r.fields, FieldType rs r f

instance : Decidable (Nominal rs r) := by unfold Nominal; infer_instance

end Vive.Core.Typing
