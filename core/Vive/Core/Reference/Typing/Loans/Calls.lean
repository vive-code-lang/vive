-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Parameters
import Vive.Core.ByteInputsProof

/-! Every occurrence of an incoming descriptor passed to a concrete callee
    occupies a live borrowed formal of that callee. Window restoration
    reinstates the parent before writing the returned slots in order. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing

variable {g : Env} {i j : Nat} {a : Slot} {xs : List Nat} {d : Proc}

/-- Each live loan in the input is still the same descriptor after a return. -/
def Same (d : Proc) (input slots : Slots) := ∀ i, Original d i → slots[i]? = input[i]?

private theorem forwarded (app : Application g d [] xs ws) (target : g.callee name = some d)
    (reads : Reads g f (.call name [] xs ws)) (loan : (g.ty i).isLoan) (live : f[i]? = some .live)
    (actual : xs[j]? = some i) (formal : d.args[j]? = some a) : a.live ∧ a.ty.isLoan := by
  have valid := actual_live target reads actual formal
  have present : a.live := by
    cases b : a.live
    · simp [Holds,live,b] at valid
    · rfl
  refine ⟨present,?_⟩
  have kind := (actual_type app actual formal).1
  simp only [List.zip_nil_right,Disposal.subst_empty] at kind
  rcases kind with eq | ⟨_,ty⟩
  · rwa [←eq]
  · rw [ty]; rfl

private theorem named (app : Application g d [] xs ws) (target : g.callee name = some d)
    (reads : Reads g f (.call name [] xs ws)) (loan : (g.ty i).isLoan) (live : f[i]? = some .live)
    (pair : (i,j) ∈ xs.zipIdx) : Original d j := by
  have actual := List.mem_zipIdx_iff_getElem?.mp pair
  have bound := app.2.1 ▸ (List.getElem?_eq_some_iff.mp actual).1
  have formal := getElem?_pos d.args j bound
  exact ⟨_,formal,forwarded app target reads loan live actual formal⟩

private theorem retained (sig : Signature (env p d plan)) (app : Application g d [] xs ws)
    (target : g.callee name = some d) (reads : Reads g f (.call name [] xs ws))
    (loan : (g.ty i).isLoan) (live : f[i]? = some .live) (member : (i,a) ∈ xs.zip d.args) :
    capture g d xs i a ok = none := by
  obtain ⟨j,inside,eq⟩ := List.mem_iff_getElem.mp member
  rw [List.getElem_zip] at eq
  cases eq
  rw [List.length_zip] at inside
  have formal := getElem?_pos d.args j (by omega)
  obtain ⟨ready,t⟩ := forwarded app target reads loan live (getElem?_pos xs j (by omega)) formal
  have borrow := loan_borrowed t
  obtain ⟨none_,yes⟩ := borrowed_formal (ok := ok) sig formal borrow
  simp [capture,formalRoots,origins,none_.mp ready,yes ready,borrow]

theorem logical_call (sig : Signature (env p d plan)) (app : Application g d [] xs ws)
    (target : g.callee name = some d) (reads : Reads g f (.call name [] xs ws))
    (loan : (g.ty i).isLoan) (live : f[i]? = some .live) :
    (result g f (.call name [] xs ws) ok)[i]? = some .live := by
  rw [← live]
  apply assigned
  simp only [updates,target,Option.getD_some]
  rintro ⟨k,v⟩ hit eq
  obtain ⟨⟨j,s⟩,pair,made⟩ := List.mem_filterMap.mp hit
  obtain ⟨_,value,e⟩ := Option.map_eq_some.mp made
  cases e
  change j = i at eq
  subst j
  rw [retained sig app target reads loan live pair] at value
  contradiction

theorem physical_call (app : Application g d [] xs ws) (target : g.callee name = some d)
    (reads : Reads g f (.call name [] xs ws)) (loan : (g.ty i).isLoan) (live : f[i]? = some .live)
    (prepared : prepareCall s xs ws = .ok (some (args,parents))) (kept : Same d args slots) :
    (restoreArgs (moveArgs s xs) xs (restoreParents parents slots))[i]? = s[i]? := by
  apply ScalarInputs.restoreArgs_preserves_slot
  intro j pair
  exact ByteInputs.restores_input prepared pair (kept j (named app target reads loan live pair))

theorem Same.entry (preserved : Same q.decl (entrySlots q args) slots) (arity : args.size = q.decl.args.length) :
    Same q.decl args slots := by
  intro i input
  rw [preserved i input,entrySlots,Array.getElem?_append_left]
  rw [arity]
  obtain ⟨_,hit,_⟩ := input
  exact (List.getElem?_eq_some_iff.mp hit).1

end Vive.Core.Reference.Typed.Loans
