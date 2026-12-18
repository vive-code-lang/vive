-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Creation.Claims
import Vive.Core.Check.OperandTypes.Copies
import Vive.Core.Typing.Positions.Effects

/-! An ordinary value write carries no declared loan, unless the
    producer moves a position or issues a descriptor from a lender. -/
namespace Vive.Core.Check.Flow.Creation
open Typing
open Join (Source)
open OperandScope (Copies)
variable {g : Env} {i : Nat}

private theorem required (src : Source g) (named : g.roots i = some r) (none_ : loanSource op (g.ty i) = none) :
    needsOrigin g.records op (g.ty i) := by
  by_cases loan : (g.ty i).isLoan
  · simp [needsOrigin,loan,none_]
  by_cases scope_ : (g.ty i).scopedRoots? g.records = none
  · rw [src.value (roots_bound named) ⟨Bool.eq_false_iff.mpr loan,scope_⟩] at named
    contradiction
  exact Bool.or_eq_true_iff.mpr (.inl (Option.isSome_iff_ne_none.mpr scope_))

private theorem copy_value (permit : Requirements.Valid rs .duplicate ty) : Join.ValueType rs ty := by
  obtain ⟨xs,legal,_⟩ := permit.children
  refine ⟨?_,copy_unscoped legal⟩
  cases ty <;> first | rfl | contradiction

theorem unrooted (src : Source g) (one : direct op) (types : Shape g op) (copies : Copies g op)
    (fresh : ∀ a d, op ≠ .move a d) (write : (.write,i) ∈ (operands op).1) (missing : loanSource op (g.ty i) = none) :
    g.roots i = none := by
  cases named : g.roots i
  · rfl
  have copy : ∀ dst e, op = .scalar dst e → (.duplicate,g.ty i) ∉ usedBy g op := by
    intro dst e eq used
    subst op
    rw [src.value (roots_bound named) (copy_value (copies.valid used))] at named
    contradiction
  have position := named_write (fun _ => src.typed) src.fields types (required src named missing) copy write
  cases position <;> first | contradiction | exact (fresh _ _ rfl).elim

end Vive.Core.Check.Flow.Creation
