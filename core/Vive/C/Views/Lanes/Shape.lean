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

def Limit.away (vars : Vars) (i : Nat) : Limit → Bool
  | .fixed _ => true
  | .arg p => word? vars p != some i

def validTarget (w : Worker) (p : Plan) (f : Fields) (acc : Nat) : Prop := match p.target with
  | none => True
  | some dst => word? w.vars dst = some acc ∧ acc ≠ f.cursor ∧ acc ≠ f.source ∧ acc ≠ f.last ∧ p.range.limit.away w.vars acc

instance : Decidable (validTarget w p f i) := by unfold validTarget; split <;> infer_instance

structure Layout (w : Worker) (p : Plan) where
  pos : Fields
  valid : pos.valid w p
  acc : Nat
  ready : validTarget w p pos acc

structure Shape (w : Worker) (p : Plan) extends Layout w p where
  budget : ∀ b ∈ p.batches, p.method.fits b
  defined : p.defined
  steps : Path w p (chooses p) (p.fallback,.advanced) p.fallback .enter (cost w p)

def shape (w : Worker) (p : Plan) : Option (Shape w p) := do
  let r := Fields.mk (← view? w.vars p.range.source) (← word? w.vars p.range.cursor) (← word? w.vars p.last)
  let acc := (p.target.bind (word? w.vars)).getD 0
  if ok : r.valid w p ∧ validTarget w p r acc ∧ (∀ b ∈ p.batches, p.method.fits b) ∧ p.defined then
    let ⟨value,found⟩ ← (cycle w p).attach
    return ⟨⟨r,ok.1,acc,ok.2.1⟩,ok.2.2.1,ok.2.2.2,by rw [cost,found]; exact value.property⟩
  none
end Vive.C.Views.Lanes
