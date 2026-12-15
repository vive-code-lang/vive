-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Seeking.Path
import Vive.C.Views.Lanes.Shape

/-! Both external bounds are stable at each backedge. The
    scalar labels cycle to the original physical search prelude. -/
namespace Vive.C.Views.Seeking

def Query.defined : Query → Prop
  | .needle | .repeated | .masked .. => True
  | .while_ e =>
    (∀ d ∈ e, ∀ o ∈ Scalar.Scoped.references d.1, o = .outer (.name "byte")) ∧
    ∀ x ∈ Lanes.bytes, ((Query.while_ e).permit 0 x).isSome
instance : Decidable (Query.defined q) := by cases q <;> unfold Query.defined <;> infer_instance

def Shortcut (w : Worker) (p : Plan) :=
  ∀ l, p.exit? = some l → Lanes.Path w p.lap (misses p) (l,.loaded) p.direct .enter (finalCost w p l)

private def shortcut (w : Worker) (p : Plan) : Option (PLift (Shortcut w p)) := do
  match hit : p.exit? with
  | none => return ⟨by simp [Shortcut,hit]⟩
  | some l =>
    let ⟨value,found⟩ ← (finalPath w p l).attach
    return ⟨by
      intro target eq
      cases Option.some.inj (hit.symm.trans eq)
      rw [finalCost,found]
      exact value.property⟩

structure Shape (w : Worker) (p : Plan) extends Lanes.Layout w p.lap where
  apart : p.key.apart pos w.vars
  defined : p.query.defined
  miss : Shortcut w p
  steps : Lanes.Path w p.lap (chooses p) (p.head,.advanced) p.direct .enter (cost w p)

def shape (w : Worker) (p : Plan) : Option (Shape w p) := do
  let r := Lanes.Fields.mk (← view? w.vars p.view) (← word? w.vars p.cursor) (← word? w.vars p.last)
  if ok : r.valid w p.lap ∧ p.key.apart r w.vars ∧ p.query.defined then
    let ⟨value,found⟩ ← (cycle w p).attach
    let ⟨rest⟩ ← shortcut w p
    return ⟨⟨r,ok.1,0,True.intro⟩,ok.2.1,ok.2.2,rest,by rw [cost,found]; exact value.property⟩
  none

end Vive.C.Views.Seeking
