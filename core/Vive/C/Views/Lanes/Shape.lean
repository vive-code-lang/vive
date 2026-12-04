-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Lanes.Path

/-! Check the physical field bindings, initialized trial expressions
    on all 256 bytes, and the complete path of one scalar iteration. -/
namespace Vive.C.Views.Lanes
open Scalar (Expr Place)

structure Fields where
  source : Nat
  cursor : Nat
  last : Nat

def Limit.apart (r : Fields) (vars : Vars) : Limit → Prop
  | .fixed _ => True
  | .arg p => (word? vars p).any fun v => v != r.cursor && v != r.last
instance : Decidable (Limit.apart r vars l) := by cases l <;> unfold Limit.apart <;> infer_instance

abbrev Fields.valid (f : Fields) (w : Worker) (p : Plan) :=
  word? w.vars p.range.cursor = some f.cursor ∧ word? w.vars p.last = some f.last ∧ view? w.vars p.range.source = some f.source ∧
  f.source ≠ f.cursor ∧ f.source ≠ f.last ∧ f.cursor ≠ f.last ∧ p.range.limit.apart f w.vars

abbrev Plan.defined (p : Plan) :=
  (∀ e ∈ p.tests, ∀ o ∈ Scalar.Scoped.references e, o = .outer (.name "lv0")) ∧
  ∀ x ∈ bytes, (p.trial x).isSome

structure Shape (w : Worker) (p : Plan) where
  pos : Fields
  valid : pos.valid w p
  defined : p.defined
  steps : Path w p p.fallback .enter (cost w p)

def shape (w : Worker) (p : Plan) : Option (Shape w p) := do
  let r := Fields.mk (← view? w.vars p.range.source) (← word? w.vars p.range.cursor) (← word? w.vars p.last)
  if ok : r.valid w p ∧ p.defined then
    let ⟨value,found⟩ ← (cycle w p).attach
    have hit : cycle w p = some value := found
    have count : cost w p = value.val := by rw [cost,hit]; rfl
    return ⟨r,ok.1,ok.2,count.symm ▸ value.property⟩
  none
end Vive.C.Views.Lanes
