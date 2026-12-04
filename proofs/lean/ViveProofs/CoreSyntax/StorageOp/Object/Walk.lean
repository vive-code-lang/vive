-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Object.Selection

/-! Replay the declared route through the compiler's offset
    accumulator. Each product field is specialized at the
    type arguments of its containing declaration. -/
namespace ViveProofs.CoreSyntax.StorageOp.Object
open Vive.Core
open Vive.Core.Reference
open ObjectShape (describes)

abbrev Cursor := MProd Nat (MProd ObjectShape Ty)

def Advances (rs : List Record) (step : String → Cursor → Result (ForInStep Cursor)) :=
  ∀ name args r label (i a off : Nat) (fs : List ObjectShape),
    rs.find? (·.name == name) = some r → (r.fieldsAt args).findIdx? (·.name == label) = some i →
    step label ⟨off,.product a fs,.named name args⟩ =
      .ok (.yield ⟨off + (ObjectShape.product a fs).layout.offsets[i]!,fs[i]!, (r.fieldsAt args)[i]!.ty⟩)

theorem through (names : ObjectCodec.Names rs root labels ids leaf)
    (ok : describes rs parent root) (pos : ObjectCodec.Path parent ids child shift) :
    describes rs child leaf ∧ ∀ step, Advances rs step → ∀ off,
      forIn labels (⟨off,parent,root⟩ : Cursor) step = .ok ⟨off+shift,child,leaf⟩ := by
  induction names generalizing parent child shift with
  | root => cases pos; exact ⟨ok,fun _ _ _ => rfl⟩
  | @field name r args label i labels ids end_ found index _ ih =>
    obtain ⟨a,fs,rfl⟩ := full ok
    obtain ⟨next,place⟩ := ObjectCodec.field found (ObjectCodec.generated ok) (ObjectCodec.by_name index).1
    cases pos with
    | step here tail =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (here.symm.trans place))
      obtain ⟨descr,take⟩ := ih (ObjectShape.ofType_describes next) tail
      refine ⟨descr,?_⟩
      intro step advances off
      rw [List.forIn_cons,advances name args r label i a off fs found index,←Nat.add_assoc]
      exact take _ advances _

end ViveProofs.CoreSyntax.StorageOp.Object
