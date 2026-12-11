-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Frame.Availability

/-! Earlier scalar values must survive intervening operands. Check every
    predecessor using the actual write footprints. -/
namespace Vive.Compiler.Correspondence.Frame.ReadUse
open Core Reference Order
variable {initial : Slots}

def lifetime (r : ReadUse) : Lifetime := ⟨.reg r.place,.reg r.saved,r.start,r.stop⟩

abbrev Copy (op : Op) (dst src : Nat) := Lifetime.Copy op (.reg src) (.reg dst)
abbrev Begins (r : ReadUse) := Lifetime.Begins r.lifetime
abbrev Protects (r : ReadUse) := Lifetime.Protects r.lifetime
abbrev Valid (r : ReadUse) := Lifetime.Valid r.lifetime

def certify (checks : Lifetime.Checks p q) : Result (PLift (∀ r ∈ p.script.reads, r.Valid p q.decl.slots.length)) :=
  letI (r : ReadUse) : Decidable (r.Valid p q.decl.slots.length) := checks.valid r.lifetime
  if ok : ∀ r ∈ p.script.reads, r.Valid p q.decl.slots.length then .ok ⟨ok⟩
  else .error "an earlier scalar operand may change while evaluating the later operands"

/-- In the very same execution history, the value presented at the use
    is the one held before the later operands ran. -/
theorem Valid.saved (v : Valid r p initial.size) (member : r ∈ p.script.reads)
    (ran : Order.Authored p dec policy initial i s log) (inside : during r i) :
    ∃ xs u, xs <+: log ∧ Order.Authored p dec policy initial r.start u xs ∧
      liveAt s r.saved = liveAt u r.place := by
  refine Lifetime.Valid.saved v ?_ ran inside
  intro i op permit active
  have safe := of_decide_eq_true (Bool.and_eq_true_iff.mp permit).2
  exact safe _ (List.mem_append_right _ member) active

end Vive.Compiler.Correspondence.Frame.ReadUse
