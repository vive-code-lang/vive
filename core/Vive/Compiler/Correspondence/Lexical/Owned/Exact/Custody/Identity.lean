-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Custody.Inventory

/-!
# Determining the release order within a caller

The lexical reservation fixes the capacity and the multiplicity
of each identity. If each caller holds at most one distinct
identity of each receipt kind, this also fixes the complete order
of both logs. The stack may contain many such callers, each
holding a different identity.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Custody

open Core Reference
open Paths (Location Focus Event)
open Interruption (Stack Origin Pending)
open Reference.Ownership (Asset)
open Destruction (Inventory)

variable {g : Checked} {ctx : Session g σ} {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

structure Permutes (left right : Inventory) : Prop where
  owners : left.owners.Perm right.owners
  handles : left.handles.Perm right.handles
  capacity : left.capacity = right.capacity

private theorem count [DecidableEq α] [BEq α] [LawfulBEq α] (x : α) (xs : List α) :
    @List.count _ instBEqOfDecidableEq x xs = xs.count x := by
  induction xs with
  | nil => rfl
  | cons y _ ih => by_cases eq : y = x <;> simp [List.count_cons,eq,ih]

private theorem recover [DecidableEq α] [BEq α] [LawfulBEq α] {xs ys : List α} (same : ∀ x, xs.count x = ys.count x) :
    xs.Perm ys := List.perm_iff_count.mpr fun x => (count x xs).trans ((same x).trans (count x ys).symm)

theorem permutes (same : amounts x = amounts y) : Permutes x y :=
  ⟨recover (fun i => congrFun same (.owner i)),
    recover (fun t => congrFun same (.handle t)),congrFun same .capacity⟩

theorem Fits.each {i : Nat} (first : Fits input events origin xs) (second : Fits input events origin ys)
    (x : xs[i]? = some v) (y : ys[i]? = some w) : Permutes v w := by
  apply permutes
  have eq := congrArg (fun l : List Stock => l[i]?) (first.trans second.symm)
  simpa [x,y] using eq

def OnlyOne (f : α → Nat) := ∀ i j, 0 < f i → 0 < f j → i = j

def Single (s : Stock) := OnlyOne (s ∘ Asset.owner) ∧ OnlyOne (s ∘ Asset.handle)

private theorem ordered [BEq α] [LawfulBEq α] {xs ys : List α} (perm : xs.Perm ys)
    (only : OnlyOne xs.count) : xs = ys := by
  cases xs with
  | nil => exact perm.symm.eq_nil.symm
  | cons head tail =>
    have fixed (x : α) (mem : x ∈ head :: tail) : x = head :=
      only x head (List.count_pos_iff.mpr mem) (List.count_pos_iff.mpr (.head tail))
    have left := List.eq_replicate_of_mem fixed
    have right := List.eq_replicate_of_mem (fun x h => fixed x (perm.mem_iff.mpr h))
    rw [perm.length_eq] at left
    exact left.trans right.symm

theorem fixed (same : amounts x = amounts y) (single : Single (amounts x)) : x = y := by
  obtain ⟨owners,handles,cap⟩ := permutes same
  have a := ordered owners single.1
  have b := ordered handles single.2
  cases x; cases y; cases a; cases b; cases cap; rfl

private theorem equal (same : List.map amounts xs = List.map amounts ys)
    (one : ∀ s ∈ xs.map amounts, Single s) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons h t ih =>
    cases ys with
    | nil => contradiction
    | cons x tail =>
      obtain ⟨first,later⟩ := List.cons.inj same
      rw [fixed first (one _ (.head _)),ih later (fun s mem => one s (.tail _ mem))]

def Ordered (input : Focus σ) (events : List (Event σ)) (origin : Origin σ) :=
  ∀ s ∈ reserves input input origin events, Single s

theorem Fits.unique (first : Fits input events origin xs) (second : Fits input events origin ys)
    (order : Ordered input events origin) : xs = ys := by
  refine equal (first.trans second.symm) ?_
  rw [first]
  exact order

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Custody
