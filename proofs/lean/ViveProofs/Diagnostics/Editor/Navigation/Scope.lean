-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Index
import ViveProofs.HashMaps

/-! Lexical lookup consults local places, the active namespace and globals in order. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open Lean.Lsp (Position)

open Bindings (latest)

private abbrev add (p : Position) (m : Symbols) (key : String) (xs : List Binding) :=
  (latest p xs).elim m (m.insert key)

private theorem folded (xs : List (String × List Binding)) (g : Symbols)
    (same : ∀ v, (k,v) ∈ xs → latest p v = r) :
    (xs.foldl (fun e z => add p e z.1 z.2) g)[k]? =
      ((if k ∈ xs.map Prod.fst then r else none) <|> g[k]?) := by
  induction xs generalizing g with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨name,v⟩ := a
    rw [List.foldl_cons, ih _ (fun z h => same z (List.mem_cons_of_mem _ h))]
    by_cases hit : name = k
    · subst name
      simp only [add,same v (by simp)]
      cases r <;> by_cases rest : k ∈ xs.map Prod.fst <;> simp [rest]
    · by_cases rest : k ∈ xs.map Prod.fst <;> cases val : latest p v <;>
        simp [add,val,rest,Ne.symm hit,hit,Std.HashMap.getElem?_insert]

/-- A new binding shadows the previous one only at its own name and within its scope. -/
theorem added (bs : Bindings) (b : Binding) (k : String) (p : Position) :
    (bs.push b)[k]?.bind (latest p) =
    if b.symbol.name = k ∧ contains b.scope p then some b.symbol else bs[k]?.bind (latest p) := by
  by_cases same : b.symbol.name = k
  · simp only [Bindings.push,Std.HashMap.getElem?_alter,same]
    cases bs[k]? <;> cases h : contains b.scope p <;> simp [latest,h]
  · simp [Bindings.push,Std.HashMap.getElem?_alter,same]

/-- Inside the file, use the last namespace change at or before the cursor's line. -/
theorem family (i : Index) (p : Position) (row : Nat) (at_ : row < i.prefixes.size)
    (within : p.line < i.doc.rows.size)
    (last : ∀ j (h : j < i.prefixes.size), i.prefixes[j].1 ≤ p.line + 1 ↔ j ≤ row) :
    i.familyAt p = i.families.getD i.prefixes[row].2 {} := by
  have cut : Vive.Analysis.partitionPoint i.prefixes (fun pair => pair.1 ≤ p.line + 1) = row + 1 :=
    Vive.Analysis.partitionPoint_eq (by omega) (by intro j h; simp; have := last j h; omega)
  simp [Index.familyAt, cut, Nat.not_le.mpr within, getElem!_pos i.prefixes row at_]

theorem scope (i : Index) (p : Position) (key : String) :
    (i.scope p)[key]? = (i.locals[key]?.bind (latest p) <|> ((i.familyAt p)[key]? <|> i.globals[key]?)) := by
  have same : ∀ v, (key,v) ∈ i.locals.toList → latest p v = i.locals[key]?.bind (latest p) := by
    intro v h
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some] at h
    simp [h]
  rw [Index.scope,Std.HashMap.fold_eq_foldl_toList,folded _ _ same,HashMaps.lookup_union]
  cases h : i.locals[key]? <;>
    simp [Std.HashMap.map_fst_toList_eq_keys,Std.HashMap.mem_keys,Std.HashMap.mem_iff_contains,
      Std.HashMap.contains_eq_isSome_getElem?,h]

/-- Single-name lookup agrees with the complete lexical scope. -/
theorem visible_eq_scope (i : Index) (p : Position) : i.visible? p = ((i.scope p)[·]?) := by
  funext key
  exact (scope i p key).symm

/-- With no local of this name, declaration lookup at a call site
    preserves the global even when the enclosing scope contains slots. -/
theorem token_global (i : Index) (p : Position) (key : String)
    (no : i.locals[key]?.bind (latest p) = none) (noAlias : (i.familyAt p)[key]? = none)
    (found : i.globals[key]? = some s) :
    i.tokenScope p t key ((i.scope p)[·]?) key = some s := by
  have selected : (i.scope p)[key]? = some s := by rw [scope,no,noAlias,found];rfl
  have empty (k : Lean.Lsp.SymbolKind) : i.localKind? k p key = none := by
    unfold Index.localKind?
    cases at_ : i.locals[key]? with
    | none => rfl
    | some bs =>
      rw [at_] at no
      have absent : bs.find? (fun b => contains b.scope p) = none := Option.map_eq_none.mp no
      apply Option.map_eq_none.mpr
      apply List.find?_eq_none.mpr
      intro b mem hit
      simp only [Bool.and_eq_true] at hit
      exact List.find?_eq_none.mp absent b mem hit.2
  have ordinary : i.numericType p t key = false := by simp [Index.numericType,noAlias]
  simp only [Index.tokenScope,ordinary,selected,Index.callee?,Index.authoredCall?,empty,noAlias,found]
  by_cases call : (s.kind == .function) = true <;> simp [Option.filter,call]

end Navigation

end ViveProofs.Diagnostics.Editor
