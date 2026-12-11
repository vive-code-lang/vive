-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.State

/-! The owning leaves of a value determine the entire effect of its release,
    including the order of owner and handle receipts. -/
namespace Vive.Core.Reference.Destruction

structure Inventory where
  owners : List Nat := []
  handles : List (String × Nat) := []
  capacity : Nat := 0
  deriving Inhabited

def Inventory.followedBy (a b : Inventory) : Inventory :=
  ⟨a.owners ++ b.owners, a.handles ++ b.handles, a.capacity + b.capacity⟩

def Inventory.apply (t : Inventory) (m : Memory) : Memory :=
  { m with released := m.released ++ t.owners.toArray,
           hostReleased := m.hostReleased ++ t.handles.toArray, held := m.held - t.capacity }

private theorem apply_followedBy (a b : Inventory) (m : Memory) :
    (a.followedBy b).apply m = b.apply (a.apply m) := by
  simp [Inventory.followedBy, Inventory.apply, Array.append_assoc, Nat.sub_sub]

def children : Value → List Value
  | .record fields => fields
  | .buffer _ live => live.toList
  | .compact _ cursor => cursor.contents
  | .indexed _ cells => cells.toList.filterMap id
  | _ => []

def localInventory : Value → Inventory
  | .owner id words => ⟨[id], [], words.size⟩
  | .opaque family token => ⟨[], [(family, token)], 0⟩
  | .buffer cap _ | .compact cap _ => ⟨[], [], cap⟩
  | .indexed _ cells => ⟨[], [], cells.size⟩
  | _ => {}

def collect (entries : List (Value × Inventory)) (own : Inventory) :=
  entries.foldr (fun e tail => tail.followedBy e.2) own

/-- Each owning child contributes once, in reverse field or index order.
    References, slices, and vacant indexed cells contribute no owned child. -/
inductive Holds : Value → Inventory → Prop where
  | node (v : Value) (entries : List (Value × Inventory))
      (order : entries.map Prod.fst = children v) (each : ∀ e ∈ entries, Holds e.1 e.2) :
      Holds v (collect entries (localInventory v))

/-- Borrowing bytes gives a descriptor no owning storage ID, handle or capacity. -/
theorem byte_view_empty {view : ByteView} (account : Holds (.byteView view) t) : t = {} := by
  cases account with
  | node _ entries order _ =>
    have empty : entries = [] := by simpa [children] using order
    subst entries
    rfl

theorem release_children (v : Value) (m : Memory) :
    release v m = (children v).foldr release ((localInventory v).apply m) := by
  rw [release.eq_def]
  cases v <;> simp [children, localInventory, Inventory.apply] <;> try rfl
  case indexed n cells =>
    rw [← Array.foldr_toList, List.foldr_filterMap]
    congr 1
    funext slot state
    cases slot <;> rfl

private theorem collect_applies (entries : List (Value × Inventory)) (own : Inventory) (m : Memory)
    (each : ∀ e ∈ entries, ∀ state, release e.1 state = e.2.apply state) :
    entries.foldr (fun e state => release e.1 state) (own.apply m) = (collect entries own).apply m := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
    rw [List.foldr_cons, ih (fun e h => each e (List.mem_cons_of_mem _ h)), each head (by simp)]
    exact (apply_followedBy (collect tail own) head.2 m).symm

/-- This equation includes both logs, storage accounting and every untouched
    field of the reference memory. It assumes no relationship between prior memory and the value. -/
theorem release_inventory {v : Value} {t : Inventory} (h : Holds v t) (m : Memory) :
    release v m = t.apply m := by
  induction h generalizing m with
  | node v entries order _ ih =>
    rw [release_children, ← order, List.foldr_map]
    exact collect_applies entries (localInventory v) m ih

abbrev AccountsFor (xs : List Value) (entries : List (Value × Inventory)) : Prop :=
  entries.map Prod.fst = xs ∧ ∀ e ∈ entries, Holds e.1 e.2

private theorem inventories (xs : List Value) (each : ∀ x ∈ xs, ∃ t, Holds x t) :
    ∃ entries, AccountsFor xs entries := by
  induction xs with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x rest ih =>
    obtain ⟨head, hh⟩ := each x (by simp)
    obtain ⟨tail, order, ht⟩ := ih (fun y h => each y (List.mem_cons_of_mem _ h))
    refine ⟨(x, head) :: tail, by simp [order], ?_⟩
    intro e h
    rcases List.mem_cons.mp h with rfl | h
    · exact hh
    · exact ht e h

private theorem from_children (v : Value) (h : ∀ x ∈ children v, ∃ t, Holds x t) :
    ∃ t, Holds v t := by
  obtain ⟨entries, order, each⟩ := inventories _ h
  exact ⟨_, .node v entries order each⟩

/-- Holds covers every finite Reference value, including nested compactors and sparse indexed storage. -/
theorem inventory_exists (v : Value) : ∃ t, Holds v t := by
  suffices cover : ∀ x (m : Memory), ∃ t, Holds x t from cover v {}
  intro x m
  induction x, m using release.induct <;> apply from_children
  all_goals first
    | solve | simp [children]
    | rename_i ih
      exact fun x h => ih {} x (by simpa [children] using h)
    | rename_i ih
      intro x h
      obtain ⟨slot, hs, eq⟩ := List.mem_filterMap.mp h
      change slot = some x at eq
      exact ih {} (some x) (by simpa [eq] using hs) x rfl

theorem accountsFor_exists (values : List Value) : ∃ entries, AccountsFor values entries :=
  inventories _ (fun v _ => inventory_exists v)

def total (entries : List (Value × Inventory)) :=
  entries.foldl (fun t e => t.followedBy e.2) ({} : Inventory)

private theorem in_order (entries : List (Value × Inventory)) (t : Inventory) (m : Memory)
    (each : ∀ e ∈ entries, Holds e.1 e.2) :
    entries.foldl (fun state e => release e.1 state) (t.apply m) =
      (entries.foldl (fun s e => s.followedBy e.2) t).apply m := by
  induction entries generalizing t with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, release_inventory (each x (by simp)), ← apply_followedBy]
    exact ih _ (fun y hy => each y (List.mem_cons_of_mem _ hy))

theorem release_values (held : AccountsFor values entries) (m : Memory) :
    values.foldl (fun state v => release v state) m = (total entries).apply m := by
  obtain ⟨order,each⟩ := held
  rw [←order,List.foldl_map]
  have empty : ({} : Inventory).apply m = m := by simp [Inventory.apply]
  have execution := in_order entries {} m each
  rw [empty] at execution
  exact execution

/-- The starting frames own distinct identities disjoint from the old release logs,
    and their stored capacity fits in the memory they hold. -/
structure Separated (m : Memory) (t : Inventory) : Prop where
  uniqueOwners : t.owners.Nodup
  uniqueHandles : t.handles.Nodup
  liveOwners : ∀ id ∈ t.owners, id ∉ m.released.toList
  liveHandles : ∀ key ∈ t.handles, key ∉ m.hostReleased.toList
  capacity : t.capacity ≤ m.held

end Vive.Core.Reference.Destruction
