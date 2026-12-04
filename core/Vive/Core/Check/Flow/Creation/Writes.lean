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
  unfold direct Edits.repeated
  split <;> first | contradiction | exact .inl rfl | exact .inr rfl

private theorem rooted (h : direct op) : writeRoots g op i = loanSource op (g.ty i) := by
  unfold writeRoots
  split <;> first | contradiction | rfl

private theorem ordinary (h : direct op) (child : noChild g.caller op) : writeState g op i =
    (loanSource op (g.ty i)).elim ((g.roots i).elim .live .loan) (issued g i) := by
  simp only [writeState,Id.run,pure,bind,rooted h]
  cases loanSource op (g.ty i) <;> split <;> try rfl
  all_goals simp only [noChild] at child
  all_goals rw [child]; split <;> rfl

private theorem created (src : Source g) (one : direct op) (types : HasOperands g op) (copies : Copies g op)
    (child : noChild g.caller op) (write : (.write,i) ∈ (operands op).1) :
    creates g op i = writeState g op i := by
  rw [ordinary one child]
  have here := write_edit write
  unfold creates
  split
  · rfl
  · delta_facts at here
    subst i
    simp [loanSource,issued,ticket src types]
  · delta_facts at here
    subst i
    simp [loanSource,issued,span src types.1]
  cases loan : loanSource op (g.ty i)
  · rw [unrooted src one types.1 copies (by assumption) write loan]
    rfl
  exact borrowed_eq types.1 write loan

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
