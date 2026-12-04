-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Seeking.Path
import Vive.C.Views.Lanes.Shape

/-! Both external bounds are stable at each backedge. The
    scalar labels cycle to the original physical search prelude. -/
namespace Vive.C.Views.Seeking
open Scalar (Place Expr Tokens)
open Lanes (Limit word number Window difference)
abbrev valid (f : Lanes.Fields) (w : Worker) (p : Plan) :=
  word? w.vars p.cursor = some f.cursor ∧ word? w.vars p.last = some f.last ∧ view? w.vars p.view = some f.source ∧
  f.source ≠ f.cursor ∧ f.source ≠ f.last ∧ f.cursor ≠ f.last ∧ p.limit.apart f w.vars ∧ p.key.apart f w.vars

def Query.defined : Query → Prop
  | .needle => True
  | .while_ e =>
    (∀ o ∈ Scalar.Scoped.references e, o = .outer (.name "byte")) ∧
    ∀ x ∈ Lanes.bytes, ((Query.while_ e).permit 0 x).isSome
instance : Decidable (Query.defined q) := by cases q <;> unfold Query.defined <;> infer_instance

structure Shape (w : Worker) (p : Plan) where
  pos : Lanes.Fields
  valid : valid pos w p
  defined : p.query.defined
  steps : Path w p p.direct .enter (cost w p)

def shape (w : Worker) (p : Plan) : Option (Shape w p) := do
  let r := Lanes.Fields.mk (← view? w.vars p.view) (← word? w.vars p.cursor) (← word? w.vars p.last)
  if ok : valid r w p ∧ p.query.defined then
    let ⟨value,found⟩ ← (cycle w p).attach
    have hit : cycle w p = some value := found
    have count : cost w p = value.val := by rw [cost,hit]; rfl
    return ⟨r,ok.1,ok.2,count.symm ▸ value.property⟩
  none

end Vive.C.Views.Seeking
