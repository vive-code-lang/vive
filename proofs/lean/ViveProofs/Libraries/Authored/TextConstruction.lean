-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.TextViews
import ViveProofs.Libraries.Authored.Catalog.ByteConstruction

/-! A client can create a string from bytes, open its shared view
    and make nested checked queries. The owner includes exactly
    the source bytes and the charge is the aligned byte count. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace TextViews
open Reference.Library UTF8.Views
variable (lib : Inventory files) (origin : String)
structure Maker where
  create : Worker (lib.inModule origin) "utf8_string_from_bytes" [] Catalog.ByteConstruction.text
  open_ : Worker lib "utf8_as_str" [] Catalog.TextViews.asView
  views : Family lib .string
def owned : Result (Maker lib origin) := do
  return ⟨← Worker.read (lib.inModule origin) _ [] _,← Worker.read lib _ [] _,← certify lib .string⟩

variable {lib origin} (a : Maker lib origin) (r : UTF8.Request)
def whole := full .string (Owned.source r)
def exposed : Adapter.Call :=
  let text := some ((Owned.text r).reference)
  let m := (Owned.reply r).2
  ⟨#[text,none],m,r.policy,0,true,#[text,some (token 0 r.len)],m⟩
private theorem same : Plan.asView.spec (Owned.source r)=exposed r := by
  have text : Collection.value (Owned.source r) (Plan.holder .string)=(Owned.text r).reference :=
    congrArg Reference.Value.reference (Owned.value r)
  have len : (Plan.root .string).len (Owned.source r)=r.len := Owned.length r
  have tok : Collection.value (Owned.source r) (Plan.token 0 (Plan.length_ .string))=token 0 r.len := by
    rw [token_eq,Collection.Laws.atZero,atLength (by rw [bounded,Owned.length]; exact r.sized),Owned.length]
  let v := Collection.value (Owned.source r) (Plan.holder .string)
  let w := Collection.value (Owned.source r) (Plan.token 0 (Plan.length_ .string))
  let m := (Owned.reply r).2
  change Adapter.Call.mk #[some v,none] m r.policy 0 true #[some v,some w] m=_
  unfold v w; rw [text,tok]; rfl
structure Created : Prop where
  made : (Owned.spec r).out=Owned.slots r (Owned.text r)
  charged : (Owned.reply r).2.held=r.mem.held+Owned.physical r
  opened : a.open_.runs (exposed r)
  equal : UTF8.Agree (bytes .string (whole r)) r.data r.len
  readable : CheckedView a.views (whole r)
theorem Maker.created (a : Maker lib origin) (r : UTF8.Request) :
    a.create.runs (Owned.spec r) ∧
      ((Owned.spec r).ok ↔ UTF8.Clean r.data r.len ∧ r.len≤2^63-1 ∧ (Owned.permit r).1) ∧
      ((Owned.spec r).ok → Created a r) := by
  refine ⟨a.create.executes _,Owned.accepts _,fun h => ?_⟩
  have yes : (Owned.reply r).1 := h
  have v := Owned.fitted r h
  refine ⟨by simp [Owned.spec,Owned.output,yes],Owned.account r h,?_,?_,⟨v,?_,a.views.access _ v⟩⟩
  · rw [←same]; exact a.open_.executes _
  · simpa [whole,full] using Owned.equal r
  · simpa [whole,full,valid] using Owned.clean r h
end TextViews

end ViveProofs.Libraries.Authored
