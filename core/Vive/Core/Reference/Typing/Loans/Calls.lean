-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Parameters
import Vive.Core.Range.Restoration
import Vive.Core.Reference.Preparation
import Vive.Core.Typing.Positions.Arguments

/-! Every occurrence of an incoming descriptor passed to a concrete callee
    occupies a live borrowed formal of that callee. Window restoration
    reinstates the parent before writing the returned slots in order. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing

variable {g : Env} {i j : Nat} {a : Slot} {xs : List Nat} {d : Proc}

/-- Each live loan in the input is still the same descriptor after a return. -/
def Same (d : Proc) (input slots : Slots) := ∀ i, Original d i → slots[i]? = input[i]?

private theorem named (app : Application g d ts xs ws) (target : g.callee name = some d)
    (reads : Reads g f (.call name ts xs ws)) (loan : (g.ty i).isLoan) (live : Holds f i true)
    (pair : (i,j) ∈ xs.zipIdx) : Original d j := by
  obtain ⟨inside,actual⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp pair)
  have bound : j < d.args.length := app.2.1 ▸ inside
  have arg : (i,d.args[j]) ∈ xs.zip d.args := by
    refine List.mem_iff_getElem.mpr ⟨j,by rw [List.length_zip]; omega,?_⟩
    rw [List.getElem_zip,actual]
  exact ⟨_,getElem?_pos d.args j bound,(reads.arguments target _ arg).incoming live,app.descriptor arg loan⟩

theorem logical_call (sig : Signature (env p d plan)) (app : Application g d [] xs ws)
    (target : g.callee name = some d) (reads : Reads g f (.call name [] xs ws))
    (loan : (g.ty i).isLoan) (live : f[i]? = some .live) :
    (result g f (.call name [] xs ws) ok)[i]? = some .live :=
  (call_descriptor (callee := env p d plan) sig app target reads loan ⟨_,live,rfl⟩).trans live

theorem restored_descriptor (app : Application g d ts xs ws) (target : g.callee name = some d)
    (reads : Reads g f (.call name ts xs ws)) (loan : (g.ty i).isLoan) (live : Holds f i true)
    (prepared : prepareCall s xs ws = .ok (some (args,parents))) (kept : Same d args slots) :
    (restoreArgs (moveArgs s xs) xs (restoreParents parents slots))[i]? = s[i]? := by
  apply Range.restore_preserves_slot
  intro j pair
  exact restore_input prepared (List.mem_zipIdx_iff_getElem?.mp pair) (kept j (named app target reads loan live pair))

theorem physical_call (app : Application g d [] xs ws) (target : g.callee name = some d)
    (reads : Reads g f (.call name [] xs ws)) (loan : (g.ty i).isLoan) (live : f[i]? = some .live)
    (prepared : prepareCall s xs ws = .ok (some (args,parents))) (kept : Same d args slots) :
    (restoreArgs (moveArgs s xs) xs (restoreParents parents slots))[i]? = s[i]? :=
  restored_descriptor app target reads loan ⟨_,live,rfl⟩ prepared kept

theorem Same.entry (preserved : Same q.decl (entrySlots q args) slots) (arity : args.size = q.decl.args.length) :
    Same q.decl args slots := by
  intro i input
  rw [preserved i input,entrySlots_arg]
  rw [arity]
  obtain ⟨_,hit,_⟩ := input
  exact (List.getElem?_eq_some_iff.mp hit).1

end Vive.Core.Reference.Typed.Loans
