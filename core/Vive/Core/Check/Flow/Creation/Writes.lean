-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Creation.Values
import Vive.Core.Check.Flow.Products.Transfer

/-! Each ordinary primitive uses the same declared or immediate
    position as its declarative counterpart. -/
namespace Vive.Core.Check.Flow.Creation
open Typing
open Join (Source)
open OperandScope (Copies)
variable {g : Env} {i : Nat}

theorem direct_or_product (plain : Plain.localOp op) : direct op ∨ Product.composite op := by
  cases op
  case' bank inner => cases inner
  all_goals first | contradiction | exact .inl rfl | exact .inr rfl

private theorem rooted (h : direct op) : writeRoots g op i = loanSource op (g.ty i) := by
  cases op <;> first | rfl | contradiction

private theorem ordinary (h : direct op) (child : noChild g.caller op) : writeState g op i =
    (loanSource op (g.ty i)).elim ((g.roots i).elim .live .loan) (issued g i) := by
  have home : (if let some src := writeRoots g op i then issued g i src else (g.roots i).elim .live .loan) =
      (loanSource op (g.ty i)).elim ((g.roots i).elim .live .loan) (issued g i) := by
    rw [rooted h]
    cases loanSource op (g.ty i) <;> rfl
  cases op
  case openSlice =>
    dsimp only [writeState,Id.run]
    dsimp only [noChild] at child
    rw [child]; split <;> exact home
  all_goals exact home

private theorem created (src : Source g) (one : direct op) (types : HasOperands g op) (copies : Copies g op)
    (child : noChild g.caller op) (write : (.write,i) ∈ (operands op).1) :
    creates g op i = writeState g op i := by
  rw [ordinary one child]
  have here := write_edit write
  have loaned (free : ∀ a d, op ≠ .move a d) :
      (loanSource op (g.ty i)).elim .live (borrowed g i) =
      (loanSource op (g.ty i)).elim ((g.roots i).elim .live .loan) (issued g i) := by
    cases loan : loanSource op (g.ty i)
    · rw [unrooted src one types.1 copies free write loan]
      rfl
    exact borrowed_eq types.1 write loan
  cases op
  case' destination inner => cases inner
  case move => rfl
  case destination.claim =>
    delta_facts at here
    subst i
    dsimp only [creates,loanSource]
    simp [issued,ticket src types]
  case openSpan =>
    delta_facts at here
    subst i
    dsimp only [creates,loanSource]
    simp [issued,span src types.1]
  all_goals exact loaned (by intro _ _ bad; cases bad)

private theorem same_changes {xs : List α} {f h : α → Option β} (eq : ∀ a ∈ xs, f a = h a) :
    xs.filterMap f = xs.filterMap h := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have more := ih (fun x m => eq x (List.mem_cons_of_mem _ m))
    simp only [List.filterMap_cons,eq a List.mem_cons_self,more]

theorem writes (src : Source g) (one : direct op) (types : HasOperands g op) (copies : Copies g op)
    (child : noChild g.caller op) : Writes g op := by
  simp only [Writes,changes_roles]
  apply same_changes
  rintro ⟨role,i⟩ mem
  cases role <;> try rfl
  simp only [editing,created src one types copies child mem]

end Vive.Core.Check.Flow.Creation
