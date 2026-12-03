-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json.Basic
import Std.Classes.Ord

/-! The tree backing Lean JSON objects. The key order and entry
    membership suffice to relate field lookups to serialized rows. -/
namespace ViveProofs.Wire.ObjectTree
open Lean

abbrev Tree (α : Type) := RBNode String (fun _ => α)
abbrev Pair (α : Type) := String × α

def rows : Tree α → List (Pair α)
  | .leaf => []
  | .node _ left k v right => rows left ++ (k,v) :: rows right

def Sorted (xs : List (Pair α)) := xs.Pairwise (fun x y => x.1 < y.1)

variable {α : Type} {x y k n : String} {u v : α} {row : Pair α}
  {left right xs ys : List (Pair α)} {t : Tree α}

theorem fold (f : σ → String → α → σ) (t : Tree α) (z : σ) :
    t.fold f z = (rows t).foldl (fun s p => f s p.1 p.2) z := by
  induction t generalizing z <;> simp_all [RBNode.fold,rows]

@[simp] private theorem balance₁ (a b : Tree α) :
    rows (RBNode.balance1 a k v b) = rows a ++ (k,v) :: rows b := by
  unfold RBNode.balance1
  split <;> simp [rows,List.append_assoc]

@[simp] private theorem balance₂ (a b : Tree α) :
    rows (RBNode.balance2 a k v b) = rows a ++ (k,v) :: rows b := by
  unfold RBNode.balance2
  split <;> simp [rows,List.append_assoc]

theorem ordered : Sorted (left ++ (k,v) :: right) ↔ Sorted left ∧ Sorted right ∧
    (∀ row ∈ left, row.1 < k) ∧ (∀ row ∈ right, k < row.1) := by
  simp only [Sorted,List.pairwise_append,List.pairwise_cons,List.forall_mem_cons]
  constructor
  · rintro ⟨l,⟨higher,r⟩,sep⟩
    exact ⟨l,r,fun _ m => (sep _ m).1,higher⟩
  · rintro ⟨l,r,lower,higher⟩
    exact ⟨l,⟨higher,r⟩,fun _ m => ⟨lower _ m,fun _ h => String.lt_trans (lower _ m) (higher _ h)⟩⟩

private theorem less (h : compare x y = .lt) : x < y := by
  change compareOfLessAndEq x y = .lt at h
  unfold compareOfLessAndEq at h
  split at h
  · assumption
  · split at h <;> contradiction

private theorem greater (h : compare x y = .gt) : y < x := less (Std.OrientedCmp.lt_of_gt h)

theorem find (ord : Sorted (rows t)) : t.find compare n = some u ↔ (n,u) ∈ rows t := by
  induction t with
  | leaf => simp [RBNode.find,rows]
  | node color a k v b ihA ihB =>
    obtain ⟨l,r,lt,gt⟩ := ordered.mp ord
    simp only [RBNode.find,rows,List.mem_append,List.mem_cons,Prod.mk.injEq]
    cases h : compare n k with
    | lt =>
      have low := less h
      have hi : (n,u) ∉ rows b := fun m => String.lt_asymm low (gt _ m)
      simp [ihA l,hi,String.ne_of_lt low]
    | gt =>
      have high := greater h
      have lo : (n,u) ∉ rows a := fun m => String.lt_asymm high (lt _ m)
      simp [ihB r,lo,(String.ne_of_lt high).symm]
    | eq =>
      have eq := Std.LawfulEqCmp.eq_of_compare h
      subst n
      have lo : (k,u) ∉ rows a := fun m => String.lt_irrefl k (lt _ m)
      have hi : (k,u) ∉ rows b := fun m => String.lt_irrefl k (gt _ m)
      simp [lo,hi,eq_comm]

structure Inserted (before after : List (Pair α)) (k : String) (v : α) : Prop where
  sorted : Sorted after
  mem : ∀ row, row ∈ after ↔ row = (k,v) ∨ (row.1 ≠ k ∧ row ∈ before)

private theorem leftPut (ord : Sorted (left ++ (k,v) :: right)) (sub : Inserted left ys n u) (lt : n < k) :
    Inserted (left ++ (k,v) :: right) (ys ++ (k,v) :: right) n u := by
  obtain ⟨_,r,lower,higher⟩ := ordered.mp ord
  have small (x) (m : x ∈ ys) : x.1 < k := by
    rcases (sub.mem _).mp m with rfl|⟨_,got⟩
    · exact lt
    · exact lower x got
  refine ⟨ordered.mpr ⟨sub.sorted,r,small,higher⟩,fun row => ?_⟩
  have diff : row ∈ (k,v) :: right → row.1 ≠ n := by
    intro m
    rcases List.mem_cons.mp m with rfl|got
    · exact (String.ne_of_lt lt).symm
    · exact (String.ne_of_lt (String.lt_trans lt (higher _ got))).symm
  simp only [List.mem_append,sub.mem]
  by_cases match_ : row.1 = n
  · have outside : row ∉ (k,v) :: right := fun m => diff m match_
    simp [match_,outside]
  · simp [match_,or_assoc]

private theorem rightPut (ord : Sorted (left ++ (k,v) :: right)) (sub : Inserted right ys n u) (lt : k < n) :
    Inserted (left ++ (k,v) :: right) (left ++ (k,v) :: ys) n u := by
  obtain ⟨l,_,lower,higher⟩ := ordered.mp ord
  have big (x) (m : x ∈ ys) : k < x.1 := by
    rcases (sub.mem _).mp m with rfl|⟨_,got⟩
    · exact lt
    · exact higher x got
  refine ⟨ordered.mpr ⟨l,sub.sorted,lower,big⟩,fun row => ?_⟩
  have diff : row ∈ left → row.1 ≠ n := fun m => String.ne_of_lt (String.lt_trans (lower _ m) lt)
  have neq := String.ne_of_lt lt
  simp only [List.mem_append,List.mem_cons,sub.mem]
  by_cases match_ : row.1 = n
  · have outside : row ∉ left := fun m => diff m match_
    have other : row ≠ (k,v) := fun eq => neq ((congrArg Prod.fst eq).symm.trans match_)
    simp [match_,outside,other]
  · simp [match_,or_assoc,or_left_comm]

private theorem replace (ord : Sorted (left ++ (k,v) :: right)) :
    Inserted (left ++ (k,v) :: right) (left ++ (k,u) :: right) k u := by
  obtain ⟨l,r,lower,higher⟩ := ordered.mp ord
  refine ⟨ordered.mpr ⟨l,r,lower,higher⟩,fun row => ?_⟩
  have ldiff : row ∈ left → row.1 ≠ k := fun m => String.ne_of_lt (lower _ m)
  have rdiff : row ∈ right → row.1 ≠ k := fun m => (String.ne_of_lt (higher _ m)).symm
  simp only [List.mem_append,List.mem_cons]
  by_cases match_ : row.1 = k
  · have outside : row ∉ left := fun m => ldiff m match_
    have other : row ∉ right := fun m => rdiff m match_
    simp [match_,outside,other]
  · have other : row ≠ (k,v) := fun eq => match_ (congrArg Prod.fst eq)
    simp [match_,other,or_left_comm]

private theorem ins (ord : Sorted (rows t)) : Inserted (rows t) (rows (t.ins compare n u)) n u := by
  induction t with
  | leaf => constructor <;> simp [rows,Sorted,RBNode.ins]
  | node color a k v b ihA ihB =>
    obtain ⟨l,r,_,_⟩ := ordered.mp ord
    cases h : compare n k with
    | lt =>
      have new := leftPut ord (ihA l) (less h)
      cases color <;> simpa [RBNode.ins,rows,h] using new
    | gt =>
      have new := rightPut ord (ihB r) (greater h)
      cases color <;> simpa [RBNode.ins,rows,h] using new
    | eq =>
      have eq := Std.LawfulEqCmp.eq_of_compare h
      subst n
      have new := replace (u := u) ord
      cases color <;> simpa [RBNode.ins,rows,h] using new

theorem insert (ord : Sorted (rows t)) : Inserted (rows t) (rows (t.insert compare n u)) n u := by
  have same (t : Tree α) : rows t.setBlack = rows t := by cases t <;> rfl
  unfold RBNode.insert
  split <;> simpa only [same] using ins ord

end ViveProofs.Wire.ObjectTree
