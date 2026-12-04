-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Naming.Span
import Vive.Surface.Export.Symbols

/-! Imported, public and preserved helper names are reserved before the renaming pass. All serial probes share a single linear budget. -/
namespace ViveProofs.Cost.Naming

open Vive Vive.Surface.NameSupply

open Vive.Surface.Export.Symbols

private def gather (protect : Policy) (xs : List String) (seen : Inventory) :=
  xs.foldl (fun used n=>if protect n then used.insert n else used) seen

private theorem gathered (n : String) (protect : Policy) (xs : List String) (seen : Inventory) :
    n ∈ gather protect xs seen ↔ n ∈ seen ∨ (n ∈ xs ∧ protect n) := by
  induction xs generalizing seen with
  | nil => simp [gather]
  | cons x xs ih =>
    change n ∈ gather protect xs (if protect x then seen.insert x else seen) ↔ _
    rw [ih]
    by_cases flag : protect x <;> by_cases same : x = n <;> simp_all [Std.HashSet.mem_insert,eq_comm (a:=n)]

theorem reserved_iff (n : String) :
    n ∈ reserved protect imported entry order ↔ n = entry ∨ n ∈ imported ∨ (n ∈ order ∧ protect n) := by
  change n ∈ gather protect order (imported.insert entry) ↔ _
  rw [gathered,Std.HashSet.mem_insert]
  simp only [beq_iff_eq,eq_comm (a:=entry),or_assoc]

private theorem gathered_size (protect : Policy) (xs : List String) (seen : Inventory) :
    (gather protect xs seen).size ≤ seen.size + (xs.filter protect).length := by
  induction xs generalizing seen with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    change (gather protect xs (if protect x then seen.insert x else seen)).size ≤ _
    by_cases h : protect x
    · have c := ih (seen.insert x)
      rw [Std.HashSet.size_insert] at c
      simp only [List.filter_cons,h,if_true,List.length_cons]
      split at c <;> omega
    simpa [h] using ih seen

theorem reserved_size (protect : Policy) (imported : Inventory) (entry : String) (order : List String) :
    (reserved protect imported entry order).size ≤ imported.size + 1 + (order.filter protect).length := by
  have le_ := gathered_size protect order (imported.insert entry)
  change (reserved protect imported entry order).size ≤ _ at le_
  rw [Std.HashSet.size_insert] at le_
  split at le_ <;> omega

def charges (protect : Policy) (order : List String) := (order.filter (fun x => !protect x)).length

theorem total (protect : Policy) (order : List String) :
    charges protect order + (order.filter protect).length = order.length := by
  unfold charges
  induction order with
  | nil => rfl
  | cons x xs ih =>
    cases h : protect x <;> simp [h] <;> omega

theorem numbered : Tagged "surface_fn_" := ⟨"surface_fn".toList,'_',by decide,by decide⟩

def Used (before after_ : Table) (count : Nat) := Span before.occupied before.serial after_.occupied after_.serial count

theorem assigned (table : Table) (name : String) :
    Used table (assign protect root table name) (if protect name then 0 else 1) := by
  unfold assign
  by_cases flag : protect name
  · simp only [flag,Bool.or_true,if_true]
    exact Span.empty ..
  simp only [Bool.eq_false_iff.mpr flag,Bool.false_eq_true,if_false,Bool.or_false]
  split
  · exact Span.empty ..
  exact request numbered table.occupied table.serial

theorem allocated (order : List String) (table : Table) :
    Used table (order.foldl (assign protect root) table) (charges protect order) := by
  induction order generalizing table with
  | nil => exact Span.empty ..
  | cons x xs ih =>
    have one := assigned (root:=root) (protect:=protect) table x
    have cost := Span.plus one (ih (assign protect root table x))
    cases h : protect x <;> simpa [Used,charges,h,Nat.add_comm] using cost

/-- Starting with a batch of imported names, all numbering probes and
    the resulting occupied set fit a single linear budget. -/
theorem probes (protect : Policy) (imports : Inventory) (root publicName : String) (xs : List String) :
    let out := number protect imports root publicName xs
    let capacity := imports.size + 1 + xs.length
    out.serial - 1 ≤ capacity ∧ out.occupied.size ≤ capacity := by
  have paid : Used (starting protect imports root publicName xs)
      (number protect imports root publicName xs) (charges protect xs) := allocated ..
  have used := paid.probes
  have size := paid.size
  have bound := reserved_size protect imports publicName xs
  have len := total protect xs
  dsimp only [starting] at used size
  dsimp only
  omega

end ViveProofs.Cost.Naming
