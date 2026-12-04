-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! To compare an instruction reader with its relational meaning,
    follow the shared discriminator on the opcode and then on the
    shape of its operands. These lemmas keep each branch local. -/
namespace ViveProofs.CoreSyntax.StorageOp.Cases

theorem tag {p : Prop} [Decidable p] {x : α} {f : p → Except String α} {g : ¬p → Except String α}
    {yes : p → Prop} {no : ¬p → Prop}
    (left : ∀ h, f h = .ok x ↔ yes h) (right : ∀ h, g h = .ok x ↔ no h) :
    (dite p f g = .ok x ↔ dite p yes no) := by
  split <;> first | exact left _ | exact right _

theorem args {xs : List String} {x : α} {a : Except String α} {b : String → List String → Except String α}
    {base : Prop} {next : String → List String → Prop} (zero : a = .ok x ↔ base)
    (more : ∀ h t, b h t = .ok x ↔ next h t) :
    (List.casesOn (motive := fun _ => Except String α) xs a b = .ok x ↔
      List.casesOn (motive := fun _ => Prop) xs base next) := by
  cases xs <;> first | exact zero | exact more ..

theorem branch {p q : Prop} [Decidable p] {yes : p → Prop} {no : ¬p → Prop}
    (left : ∀ h, yes h → q) (right : ∀ h, no h → q) : dite p yes no → q := by
  split <;> first | exact left _ | exact right _

end ViveProofs.CoreSyntax.StorageOp.Cases
