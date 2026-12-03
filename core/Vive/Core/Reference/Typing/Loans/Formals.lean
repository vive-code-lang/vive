-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Storage
import Vive.Core.Reference.Typing.Loans.Writes

/-! An incoming loan retains its declaration slot at each control-flow join. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing

variable {g : Env} {i : Nat} {s : Slot} {d : Proc}

/-- A caller-owned descriptor passed to a callee in a live formal. -/
def Original (d : Proc) (i : Nat) := ∃ s, d.args[i]? = some s ∧ s.live ∧ s.ty.isLoan

theorem formal_slot (arg : d.args[i]? = some s) : (env p d plan).slots[i]? = some s :=
  by simpa [env,Proc.slots,List.getElem?_append_left (List.getElem?_eq_some_iff.mp arg).1] using arg

theorem loan_borrowed {t : Ty} (loan : t.isLoan) : t.isBorrowed := by cases t <;> first | rfl | contradiction

export Typing (protected_loan)

structure Input (g : Env) (i : Nat) : Prop where
  bound : i < g.slots.size
  formal : i < g.caller.args.length
  kind : (g.ty i).isLoan
  live : (g.slot i).live
  bare : (g.slot i).origins = none
  retain : forgettable (g.slot i) = false

theorem input (typed : WellTyped p root n) (mem : q ∈ p.procs) (old : Original q.decl i) :
    Input (env p q.decl n.plan) i := by
  obtain ⟨s,place,live,loan⟩ := old
  let g := env p q.decl n.plan
  have found : g.slots[i]? = some s := formal_slot place
  have bound := (Array.getElem?_eq_some_iff.mp found).1
  have same : g.slot i = s := by simp [Env.slot,found]
  have kind : (g.ty i).isLoan := by simpa [Env.ty,same] using loan
  have none_ := (borrowed_formal (ok := true) (typed.atProc _ mem).1.1 place (loan_borrowed loan)).1.mp live
  exact ⟨bound,(List.getElem?_eq_some_iff.mp place).1,kind,same.symm ▸ live,same.symm ▸ none_,protected_loan typed mem bound kind⟩

theorem Input.entry (h : Input g i) : (Typing.entry g)[i]? = some .live := by
  simp [Typing.entry,h.bound,Env.roots,origins,h.bare]
  simpa [Env.slot,h.bound] using h.live

theorem Input.weaken (h : Input g i) (old : f[i]? = some .live) (fit : Fits g f next) :
    next[i]? = some .live := by
  have weak := fit.get i
  rw [old] at weak
  rcases weak with eq | ⟨forget,_⟩ | ⟨reader_,_⟩
  · cases got : next[i]? <;> simp [got] at eq; simp [← eq]
  · rw [h.retain] at forget; contradiction
  · contradiction

end Vive.Core.Reference.Typed.Loans
