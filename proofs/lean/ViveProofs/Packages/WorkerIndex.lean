-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Enumeration
import Vive.Compiler.Package.Workers

/-! Each table built for a concrete package graph is a projection of
    the worker assignments. The definition lists keep encounter order
    in reverse, and each map retains its most recent eligible entry. -/
namespace ViveProofs.Packages.WorkerTable
open Vive.Core Vive.Compiler.Package

def pick (xs : List Assignment) (test : Assignment → Bool) (field : Assignment → α) :=
  (xs.reverse.find? test).map field

def localName (n : String) (a : Assignment) := a.name == n
def symbol (n : String) (a : Assignment) := a.symbol == n
def overrides (n : String) (a : Assignment) := !a.providers.isEmpty && a.symbol == n
def concrete (n : String) (a : Assignment) := a.instance_.types.isEmpty && a.instance_.name == n
def publishes (archive : Std.HashSet String) (a : Assignment) := a.materialized && (archive.contains a.instance_.name || !a.handles.isEmpty)

structure Table (archive : Std.HashSet String) (xs : List Assignment) (t : WorkerIndex) : Prop where
  rename : ∀ n, t.names[n]? = pick xs (localName n) Assignment.symbol
  origins : ∀ n, t.instances[n]? = pick xs (symbol n) Assignment.instance_
  providers : ∀ n, t.bindings[n]? = pick xs (overrides n) Assignment.providers
  roots : ∀ n, t.concrete[n]? = pick xs (concrete n) Assignment.symbol
  handles : t.handles = xs.reverse.flatMap Assignment.handles
  definitions : t.definitions = (xs.reverse.filter Assignment.materialized).map Assignment.symbol
  published : t.published = (xs.reverse.filter (publishes archive)).map Assignment.symbol

@[simp] private theorem last (p : Assignment → Bool) (f : Assignment → α) (xs : List Assignment) (x : Assignment) :
    pick (xs ++ [x]) p f = if p x then some (f x) else pick xs p f := by
  cases eq : p x <;> simp [pick,eq]

theorem Table.add (t : Table archive xs index) (a : Assignment) :
    Table archive (xs ++ [a]) (WorkerIndex.add archive index a) := by
  constructor
  · intro n; simp [WorkerIndex.add,Std.HashMap.getElem?_insert,t.rename,localName]
  · intro n; simp [WorkerIndex.add,Std.HashMap.getElem?_insert,t.origins,symbol]
  · intro n; cases eq : a.providers.isEmpty <;>
      simp [WorkerIndex.add,eq,Std.HashMap.getElem?_insert,t.providers,overrides]
  · intro n; cases eq : a.instance_.types.isEmpty <;>
      simp [WorkerIndex.add,eq,Std.HashMap.getElem?_insert,t.roots,concrete]
  · simp [WorkerIndex.add,t.handles]
  · cases eq : a.materialized <;> simp [WorkerIndex.add,eq,t.definitions]
  · cases eq : publishes archive a <;>
      simp [WorkerIndex.add,t.published,←show publishes archive a = (a.materialized && (archive.contains a.instance_.name || !a.handles.isEmpty)) from rfl,eq]

theorem built (g : Checked) (resolve : CheckedProc → Option Assignment) (archive : Std.HashSet String) :
    Table archive (g.procs.filterMap resolve) (WorkerIndex.build g resolve archive) := by
  have collect (xs : List Assignment) : Table archive xs (xs.foldl (WorkerIndex.add archive) {}) := by
    induction xs using fromLast with
    | nil => constructor <;> simp [pick]
    | append_singleton xs a ih => simpa using ih.add a
  have eq : WorkerIndex.build g resolve archive = (g.procs.filterMap resolve).foldl (WorkerIndex.add archive) {} := by
    rw [WorkerIndex.build,List.foldl_filterMap]
    congr 1
    funext i q
    cases resolve q <;> rfl
  rw [eq]
  exact collect _

theorem Table.definition (t : Table archive xs index) :
    n ∈ index.definitions ↔ ∃ a ∈ xs, a.materialized ∧ a.symbol = n := by
  simp [t.definitions,and_assoc]

theorem Table.publish (t : Table archive xs index) :
    n ∈ index.published ↔ ∃ a ∈ xs, a.materialized ∧ (a.instance_.name ∈ archive ∨ a.handles ≠ []) ∧ a.symbol = n := by
  simp [t.published,publishes,←Std.HashSet.mem_iff_contains,and_assoc]

theorem Table.name (t : Table archive xs index) : n ∈ index.names ↔ ∃ a ∈ xs, a.name = n := by
  rw [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,t.rename]
  simp [pick,localName]

theorem Table.assigned (t : Table archive xs index) (m : a ∈ xs)
    (same : ∀ b ∈ xs, b.name = a.name → b.symbol = a.symbol) :
    index.names[a.name]? = some a.symbol := by
  rw [t.rename]
  apply found_value (List.mem_reverse.mpr m) (by simp [localName])
  exact fun b hb eq => same b (List.mem_reverse.mp hb) (eq_of_beq eq)

theorem Table.root (t : Table archive xs index) (m : a ∈ xs) (plain : a.instance_.types = [])
    (same : ∀ b ∈ xs, b.instance_ = a.instance_ → b.symbol = a.symbol) :
    index.concrete[a.instance_.name]? = some a.symbol := by
  rw [t.roots]
  apply found_value (List.mem_reverse.mpr m) (by simp [concrete,plain])
  intro b hb eq
  simp only [concrete,Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at eq
  apply same b (List.mem_reverse.mp hb)
  cases ha : a.instance_ <;> cases hB : b.instance_ <;> simp_all

end ViveProofs.Packages.WorkerTable
