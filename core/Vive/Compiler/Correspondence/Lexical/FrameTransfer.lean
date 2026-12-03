-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Bank
import Vive.Core.Reference.Operations

/-! Transport the symbolic places across a local call. Input gathering
    and return writeback follow the declared operand order, so a
    repeated actual also agrees with its last restored place. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace FrameTransfer

def ready (w : Nat) (q : CheckedProc) (args : List Nat) :=
  (∀ i ∈ args, i < w) ∧ VacantLocals q q.decl.locals.length ∧
    q.decl.slots.length = args.length + q.decl.locals.length
instance : Decidable (ready w q args) := by unfold ready; infer_instance

theorem peek (h : i < (slots : Slots).size) : some slots[i]! = slots[i]? := by
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,h]

private theorem fold (ls : List α) (where_ : α → Nat) (what : α → Option Value) (meaning : α → Cell)
    (h : Bank.holds b v slots)
    (good : ∀ x ∈ ls, where_ x < slots.size ∧ (meaning x).holds v (some (what x))) :
    (ls.foldl (fun b x => Bank.put b (where_ x) (meaning x)) b).holds v
      (ls.foldl (fun slots x => slots.set! (where_ x) (what x)) slots) := by
  induction ls generalizing slots b with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨⟨fit,e⟩,all⟩ := List.forall_mem_cons.mp good
    exact ih (Bank.updated h fit e) (by simpa using all)

def resume (parent : State) (args : List Nat) (child : State) : State :=
  let parked := args.foldl (fun b i => Bank.put b i .vacant) parent.bank
  {child with bank := args.zipIdx.foldl (fun b (i,j) => b.put i (child.bank j)) parked}

theorem restored {args : List Nat} {t : State} {ret : Slots} (ok : ∀ i ∈ args, i < width) (h : State.Valid s v slots width)
    (facts : t.facts.holds v) (sizes : t.sizes.valid v) (cells : ∀ j < args.length, (t.bank j).holds v (some ret[j]!)) :
    (resume s args t).Valid v (restoreArgs (moveArgs slots args) args ret) width := by
  have inside : ∀ i ∈ args, i < slots.size := by rw [h.size]; exact ok
  have parked := fold args id (fun _ => none) (fun _ => Cell.vacant) h.bank (fun i hi => ⟨inside i hi,rfl⟩)
  refine ⟨facts,?_,by simpa [restoreArgs_size,moveArgs_size] using h.size,sizes⟩
  refine fold args.zipIdx Prod.fst (fun x => ret[x.2]!) (fun x => t.bank x.2) parked ?_
  rintro ⟨i,j⟩ idx
  obtain ⟨hit,eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp idx)
  change args[j] = i at eq
  have room := inside i (eq ▸ List.getElem_mem hit)
  refine ⟨?_,?_⟩
  · change i < (moveArgs slots args).size; simpa [moveArgs_size] using room
  · exact cells j hit

theorem resumed (ok : ready width q args) (h : State.Valid s v slots width)
    (done : State.Valid t v ret q.decl.slots.length) :
    (resume s args t).Valid v (restoreArgs (moveArgs slots args) args ret) width := by
  apply restored ok.1 h done.facts done.measured
  intro j hit
  rw [peek (by rw [done.size,ok.2.2]; omega)]; exact done.bank j

end FrameTransfer

end Vive.Compiler.Correspondence.Lexical
