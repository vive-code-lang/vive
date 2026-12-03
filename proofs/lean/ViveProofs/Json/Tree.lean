-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Std.Classes.Ord

/-! In-order fields of the red-black tree used by Lean JSON.
    The invariant needed for lookup is strict ordering by key. -/
namespace ViveProofs.Json.Tree
open Lean (RBNode)
open Lean.RBNode

abbrev Tree (α : Type) := RBNode String (fun _ => α)
abbrev Entry (α : Type) := String × α

def entries : Tree α → List (Entry α)
  | .leaf => []
  | .node _ l k v r => entries l ++ (k,v) :: entries r

theorem fold (f : β → String → α → β) (t : Tree α) (init : β) :
    t.fold f init = (entries t).foldl (fun b p => f b p.1 p.2) init := by
  induction t generalizing init with
  | leaf => rfl
  | node _ _ _ _ _ l r => simp [RBNode.fold,entries,l,r]

abbrev Before (a b : String) := compare a b = .lt

theorem Before.ne (h : Before a b) : a ≠ b := by
  intro eq; cases eq
  simp [Before,Std.compare_self] at h

theorem Before.trans (a : Before k l) (b : Before l m) : Before k m := Std.TransCmp.lt_trans a b

theorem reverse (cmp : compare (α := String) a b = .gt) : Before b a := by
  unfold Before
  rw [Std.OrientedOrd.eq_swap (a := b) (b := a),cmp]
  rfl

def Ordered (xs : List (Entry α)) := xs.Pairwise fun a b => Before a.1 b.1

def Valid (t : Tree α) := Ordered (entries t)

abbrev Earlier (xs : List (Entry α)) (k : String) := ∀ x ∈ xs, Before x.1 k

abbrev Later (k : String) (xs : List (Entry α)) := ∀ x ∈ xs, Before k x.1

theorem branch (ok : Ordered (xs ++ (k,v) :: ys)) :
    Ordered xs ∧ Ordered ys ∧ Earlier xs k ∧ Later k ys := by
  obtain ⟨l,rest,apart⟩ := List.pairwise_append.mp ok
  obtain ⟨after_,r⟩ := List.pairwise_cons.mp rest
  exact ⟨l,r,fun x hit => apart _ hit _ (.head _),after_⟩

theorem left_of (ok : Earlier xs k) (lt : Before k j) : Earlier (xs ++ [(k,v)]) j := by
  simp only [Earlier,List.forall_mem_append,List.forall_mem_singleton]
  exact ⟨fun x mem => (ok _ mem).trans lt,lt⟩

theorem right_of (lt : Before j k) (ok : Later k xs) : Later j ((k,v) :: xs) :=
  List.forall_mem_cons.mpr ⟨lt,fun _ mem => lt.trans (ok _ mem)⟩

theorem early_absent (lt : Earlier xs k) : (k,v) ∉ xs := fun m => (lt _ m).ne rfl
theorem late_absent (lt : Later k xs) : (k,v) ∉ xs := fun m => (lt _ m).ne rfl

theorem find_mem (t : Tree α) (hit : t.find compare k = some v) : (k,v) ∈ entries t := by
  induction t with
  | leaf => cases hit
  | node c l key value r ia ib =>
    rw [RBNode.find] at hit
    cases eq : compare k key <;> simp only [eq] at hit
    case lt => exact List.mem_append.mpr (.inl (ia hit))
    case gt => exact List.mem_append.mpr (.inr (.tail _ (ib hit)))
    case eq =>
      cases Std.LawfulEqCmp.eq_of_compare eq
      cases Option.some.inj hit
      exact List.mem_append.mpr (.inr (.head _))

theorem find_iff (t : Tree α) (ok : Valid t) : t.find compare k = some v ↔ (k,v) ∈ entries t := by
  induction t with
  | leaf => simp [RBNode.find,entries]
  | node c l n value r ia ib =>
    obtain ⟨a,b,left,right⟩ := branch ok
    rw [RBNode.find,entries]
    cases eq : compare k n with
    | lt =>
      simp only [List.mem_append,late_absent (right_of eq right),or_false]
      exact ia a
    | gt =>
      have miss := early_absent (v := v) (left_of (v := value) left (reverse eq))
      rw [←List.singleton_append,←List.append_assoc]
      simp only [List.mem_append,miss,false_or]
      exact ib b
    | eq =>
      cases Std.LawfulEqCmp.eq_of_compare eq
      simp only [List.mem_append,List.mem_cons,early_absent left,late_absent right,
        false_or,or_false,Option.some.injEq,Prod.mk.injEq,true_and]
      exact eq_comm

end ViveProofs.Json.Tree
