import Scalar

namespace Vive.IEEE.Scalar

private def Kind.isQuiet : (t : Kind) → t.Value → Bool
  | .word, _ => false
  | .fp p, v => match decode p v with | .nan _ quiet _ => quiet | _ => false

private def Operation.arithmetic : Operation ts t → Bool
  | .subWord | .fromBits _ | .bits _ | .neg _ => false
  | .binary .. | .convert .. | .ofWord _ | .fma _ => true

/-- A payload choice belongs to the arithmetic instruction that produced it.
    Later bit transport and comparisons observe that one chosen value. -/
def Operation.permits {t : Kind} (op : Operation ts t) (args : Values ts)
    (observed : Option t.Value) : Prop :=
  observed = op.eval args ∨
    (op.arithmetic = true ∧ ∃ ref got, op.eval args = some ref ∧ observed = some got ∧
      t.isQuiet ref = true ∧ t.isQuiet got = true)

def Code.permits {Γ : List Kind} {t : Kind} : Code Γ t → Values Γ → Option t.Value → Prop
  | .result r, state, out => out = some (r.read state)
  | .guard cmp lhs rhs rest, state, out =>
    if cmp.eval (lhs.read state) (rhs.read state) then rest.permits state out else out = none
  | .bind op args rest, state, out =>
    (op.permits (args.read state) none ∧ out = none) ∨
    ∃ v, op.permits (args.read state) (some v) ∧ rest.permits (.cons v state) out

/-- The canonical evaluator always chooses an allowed execution, including refusal. -/
theorem eval_permitted {Γ : List Kind} {t : Kind} (code : Code Γ t) (state : Values Γ) :
    code.permits state (code.eval state) := by
  induction code with
  | result _ => rfl
  | guard cmp lhs rhs rest ih =>
      simp only [Code.eval, Code.permits]
      split <;> simp_all
  | bind op args rest ih =>
      simp only [Code.eval, Code.permits]
      cases h : op.eval (args.read state) with
      | none => exact Or.inl ⟨Or.inl h.symm, rfl⟩
      | some v => exact Or.inr ⟨v, Or.inl h.symm, ih (.cons v state)⟩

end Vive.IEEE.Scalar
