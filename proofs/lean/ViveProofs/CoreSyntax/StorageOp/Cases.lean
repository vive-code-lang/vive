-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Elab.Tactic.Conv.Delta

/-! To compare an instruction reader with its relational meaning,
    follow the shared discriminator on the opcode and then on the
    shape of its operands. These lemmas keep each branch local. -/
namespace ViveProofs.CoreSyntax.StorageOp

/-- Expose the outer matcher without depending on its generated name. -/
scoped elab "unfold_head" : conv => do
  let lhs ← Lean.Elab.Tactic.Conv.getLhs
  Lean.Elab.Tactic.Conv.changeLhs (← Lean.Meta.deltaExpand lhs (fun name => lhs.getAppFn.isConstOf name))

/-- Expose the outer token match of a reader or its independent meaning. -/
macro "expose_reader" : conv => `(conv| (unfold_head; zeta; unfold_head))

namespace Cases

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

theorem operands {xs : List String} {goal base : Prop} {next : String → List String → Prop} :
    (List.casesOn (motive := fun _ => Prop) xs base next → goal) ↔
      (xs = [] → base → goal) ∧ (∀ h t, xs = h::t → next h t → goal) := by
  constructor
  · exact fun apply_ => ⟨fun eq => by subst xs; exact apply_,fun _ _ eq => by subst xs; exact apply_⟩
  · rintro ⟨a,b⟩; cases xs <;> first | exact a rfl | exact b _ _ rfl

end Cases

macro "select_cases " k:ident : tactic =>
  `(tactic|
    (conv => lhs; lhs; expose_reader
     conv => rhs; expose_reader
     dsimp only
     repeat' (apply Cases.tag <;> intro c <;> try subst $k)
     all_goals repeat' (apply Cases.args <;> try (intro hd rest))))

macro "opcode_cases " spec:ident " on " k:ident : tactic =>
  `(tactic|
    (conv in ($spec ..) => expose_reader
     dsimp only
     repeat' (apply Cases.branch <;> intro c <;> try subst $k)))

macro "operand_cases " spec:ident " on " k:ident " as " h:ident : tactic =>
  `(tactic|
    (opcode_cases $spec on $k
     all_goals repeat' first
       | exact False.elim
       | (rw [Cases.operands]
          constructor
          case' left => intro eq; subst eq
          case' right => intro v vs eq; subst eq)
     all_goals intro $h:ident))

macro "prove_tagged " spec:ident " with " hyp:ident " on " ws:ident : tactic =>
  `(tactic|
    (rcases ($ws:ident) with _ | ⟨key,args⟩
     · cases ($hyp:ident)
     refine ⟨key,args,rfl,?_⟩
     revert $hyp
     opcode_cases $spec on key
     all_goals intro hit
     all_goals first | decide | exact False.elim hit))

end ViveProofs.CoreSyntax.StorageOp
