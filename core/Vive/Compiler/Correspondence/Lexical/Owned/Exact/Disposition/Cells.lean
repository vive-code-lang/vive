-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Destruction.Unwind
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition.Order

/-!
# Physical positions contributing to a saved caller

A transferred operand leaves its original position vacant.
Likewise, an inert typed position contributes no release.
Unwinding the saved caller visits the remaining cells in
reverse declaration order.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition

open Core Reference Marked
open Paths (Focus Location Event Active)
open Interruption (Pending Origin Stack)
variable {g : Checked} {ctx : Session g σ} {p : Program}


private def keep (g : Checked) (notes : Typing.Notes) (q : CheckedProc) (pc : Nat) (args : List Nat) (i : Nat) :=
  !args.contains i && !inertSlot g notes q pc i

def cells (g : Checked) (notes : Typing.Notes) (q : CheckedProc) (pc : Nat) (args : List Nat) :=
  (List.range q.decl.slots.length).reverse.filter (keep g notes q pc args)

private theorem gather (s : Slots) : (List.range s.size).map (s[·]!) = s.toList := by
  apply List.ext_getElem (by simp)
  intro i ok _
  have hit : i < s.size := by simpa using ok
  simp [getElem!_pos s i hit]

private theorem values (s : Slots) :
    (s.toList.filterMap id).reverse = (List.range s.size).reverse.filterMap (s[·]!) := by
  rw [←gather s]
  simp [Function.comp_def]

private theorem prune (xs : List Nat) (left right : Nat → Option Value) (keep_ : Nat → Bool)
    (kept : ∀ i, keep_ i → left i = right i)
    (free : ∀ i v, keep_ i = false → left i = some v → ∀ m, Reference.release v m = m) (m : Memory) :
    release (xs.filterMap left) m = release ((xs.filter keep_).filterMap right) m := by
  unfold release
  induction xs generalizing m with
  | nil => rfl
  | cons i tail ih =>
    cases h : keep_ i
    · cases l : left i with
      | none => simpa [l,h] using ih m
      | some v => simpa [l,h,free i v h l m] using ih m
    · have eq := kept i h
      cases r : right i <;> simp [h,eq,r,ih]

private theorem preserved {s : Slots} (here : keep g notes q pc args i) :
    (moveArgs s args)[i]! = s[i]! := by
  have no : i ∉ args := by simpa using (Bool.and_eq_true_iff.mp here).1
  rw [Reference.moveArgs_value, if_neg no]

private theorem ignored {a : Location σ} (live : Active p ctx a)
    (here : keep g ctx.notes a.proc a.pc args i = false) (held : (moveArgs a.slots args)[i]! = some v) :
    ∀ m, Reference.release v m = m := by
  rw [Reference.moveArgs_value] at held
  split at held <;> try contradiction
  rename_i retained
  have inert : inertSlot g ctx.notes a.proc a.pc i = true := by
    simpa [keep,retained] using here
  exact live.running.reached.harmless v held inert

theorem remaining {a : Location σ} (live : Active p ctx a) (args : List Nat) (m : Memory) :
    Machine.unwindStack [a.frame.save args parents y z] m =
      release ((cells g ctx.notes a.proc a.pc args).filterMap (a.slots[·]!)) m := by
  obtain ⟨_,active⟩ := live.running.reached.active
  have width : a.slots.size = a.proc.decl.slots.length := by
    simpa [Typing.env] using active.physical.size.trans active.physical.width
  rw [Destruction.unwind_in_order]
  change release (Destruction.unwindValues [(a.frame.save args parents y z).caller]) m = _
  simp only [Destruction.unwindValues,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change release (((moveArgs a.slots args).toList.filterMap id).reverse) m = _
  rw [values,moveArgs_size,width]
  exact prune _ _ _ _ (fun _ h => preserved h) (fun _ _ h => ignored live h) m

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition
