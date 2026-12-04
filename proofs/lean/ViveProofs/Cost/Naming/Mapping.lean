-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Naming.Reservations

/-! Every numbered helper has its own fresh symbol. The public root always keeps the requested name. -/
namespace ViveProofs.Cost.Naming

open Vive Vive.Surface.NameSupply

open Vive.Surface.Export.Symbols

structure Mapping (root entry : String) (taken : Inventory) (t : Table) : Prop where
  initial : 1 ≤ t.serial
  publicName : t.names[root]? = some entry
  reserved : ∀ n ∈ taken, n ∈ t.occupied
  recorded : ∀ (key n : String), t.names[key]? = some n → n ∈ t.occupied
  unique : ∀ (a b n : String), t.names[a]? = some n → t.names[b]? = some n → a = b
  created : ∀ (key n : String), key ≠ root → t.names[key]? = some n →
    ∃ i, 1 ≤ i ∧ i < t.serial ∧ n = candidate "surface_fn_" i ∧ n ∉ taken

private theorem begin_ (root entry : String) (taken : Inventory) (h : entry ∈ taken) :
    Mapping root entry taken ⟨({} : Std.HashMap String String).insert root entry,taken,1⟩ := by
  have get_ (key n : String) (found : (({} : Std.HashMap String String).insert root entry)[key]? = some n) :
      key = root ∧ n = entry := by
    rw [Std.HashMap.getElem?_insert] at found
    by_cases eq : root = key <;> simp [eq] at found
    exact ⟨eq.symm,found.symm⟩
  exact ⟨Nat.le_refl _,by simp,fun _ m=>m,fun key n read_ => (get_ key n read_).2.symm ▸ h,
    fun a b n x y => (get_ a n x).1.trans (get_ b n y).1.symm,
    fun key n other read_ => (other (get_ key n read_).1).elim⟩

private theorem fetch (table : Table) (key value a n : String)
    (read_ : (table.names.insert key value)[a]? = some n) :
    (a = key ∧ n = value) ∨ table.names[a]? = some n := by
  rw [Std.HashMap.getElem?_insert] at read_
  split at read_
  · exact Or.inl ⟨(eq_of_beq (by assumption)).symm,(Option.some.inj read_).symm⟩
  exact Or.inr read_

theorem Mapping.install (h : Mapping root entry taken table) (key : String) (ne : key ≠ root)
    (after_ : table.serial ≤ i) (name : String) (created : name = candidate "surface_fn_" i) (vacant : name ∉ table.occupied) :
    Mapping root entry taken ⟨table.names.insert key name,table.occupied.insert name,i+1⟩ := by
  have prev := h.initial
  have new_ : name ∉ taken := fun m=>vacant (h.reserved name m)
  have save (y) (hy : y ∈ table.occupied) : y ∈ table.occupied.insert name := Std.HashSet.mem_insert.mpr (.inr hy)
  refine ⟨by change 1 ≤ i+1; omega,by simp [Std.HashMap.getElem?_insert,ne,h.publicName],
    fun n m=>save n (h.reserved n m),?_,?_,?_⟩
  · intro a n read_
    rcases fetch table key name _ _ read_ with ⟨_,rfl⟩ | prior
    · simp
    exact save n (h.recorded a n prior)
  · intro a b n x y
    rcases fetch table key name a n x with ⟨first,eq⟩ | old
    · rcases fetch table key name b n y with ⟨second,_⟩ | old
      · exact first.trans second.symm
      exact (vacant (eq ▸ h.recorded _ _ old)).elim
    rcases fetch table key name b n y with ⟨_,eq⟩ | other
    · exact (vacant (eq ▸ h.recorded _ _ old)).elim
    exact h.unique a b n old other
  intro a n different read_
  change ∃ j, 1 ≤ j ∧ j < i+1 ∧ n = _ ∧ _
  rcases fetch table key name a n read_ with ⟨_,eq⟩ | old
  · exact ⟨i,by omega,by omega,eq.trans created,eq.symm ▸ new_⟩
  obtain ⟨j,lo,hi,form,safe⟩ := h.created _ _ different old
  exact ⟨j,lo,by omega,form,safe⟩

theorem Mapping.next (h : Mapping root entry taken table) (key : String) :
    Mapping root entry taken (assign policy root table key) := by
  obtain ⟨j,found,_⟩ := finite (covered (stem:="surface_fn_") (start:=table.serial) table.occupied)
  unfold assign
  by_cases eq : key = root
  · simpa [eq] using h
  split
  · exact h
  rw [found.result]
  exact h.install key eq found.mono _ rfl (by simp [Std.HashSet.mem_iff_contains,found.fresh])

theorem Mapping.advance (h : Mapping root entry taken table) (xs : List String) :
    Mapping root entry taken (xs.foldl (assign policy root) table) := by
  induction xs generalizing table with
  | nil => exact h
  | cons x xs ih => exact ih (h.next x)

theorem mapping (policy : Policy) (imports : Inventory) (root target : String) (names : List String) :
    Mapping root target (reserved policy imports target names) (number policy imports root target names) :=
  (begin_ root target (reserved policy imports target names) ((reserved_iff target).mpr (.inl rfl))).advance names

private theorem appended (t : Table) (key x : String) :
    x ∈ (assign policy root t key).names ↔ x ∈ t.names ∨ (x = key ∧ x ≠ root ∧ ¬policy x) := by
  unfold assign
  by_cases same : x = key
  · subst key
    by_cases a : x = root <;> by_cases b : policy x <;> simp [a,b]
  by_cases yes : key == root || policy key <;> simp [yes,same,Ne.symm same]

private theorem keys (xs : List String) (t : Table) (x : String) :
    x ∈ (xs.foldl (assign policy root) t).names ↔ x ∈ t.names ∨ (x ∈ xs ∧ x ≠ root ∧ ¬policy x) := by
  induction xs generalizing t with
  | nil => simp
  | cons n ns ih => rw [List.foldl_cons,ih,appended,List.mem_cons,or_and_right,or_assoc]

theorem domain (x : String) :
    x ∈ (number policy imports root target order).names ↔ x = root ∨ (x ∈ order ∧ ¬policy x) := by
  unfold number
  rw [keys]
  by_cases eq : x = root
  · simp [starting,eq]
  simp [starting,eq,Ne.symm eq]

end ViveProofs.Cost.Naming
