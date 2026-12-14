-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Index
import ViveProofs.HashMaps

/-! Lexical lookup consults local places, the active namespace and globals in order. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open Lean.Lsp (Position)

def applicable (p : Position) (key : String) (b : Binding) := contains b.scope p && b.symbol.name == key

def latest (p : Position) (key : String) (bs : List Binding) := (bs.reverse.find? (applicable p key)).map (·.symbol)

private def add (p : Position) (env : Symbols) (b : Binding) :=
  if contains b.scope p then env.insert b.symbol.name b.symbol else env

private theorem latest_cons (b : Binding) :
    latest p k (b :: bs) = (latest p k bs <|> (if applicable p k b then some b.symbol else none)) := by
  unfold latest
  rw [List.reverse_cons,List.find?_append]
  cases h : bs.reverse.find? (applicable p k) <;> cases e : applicable p k b <;> simp [h,e]

private theorem names (xs : List Binding) (g : Symbols) :
    (xs.foldl (add p) g)[key]? = (latest p key xs <|> g[key]?) := by
  induction xs generalizing g with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons,ih,latest_cons]
    cases latest p key bs
    · by_cases ok : contains b.scope p <;> by_cases same : b.symbol.name = key <;>
        simp [add,applicable,ok,same,Std.HashMap.getElem?_insert]
    · rfl

/-- Inside the file, use the last namespace change at or before the cursor's line. -/
theorem family (i : Index) (p : Position) (row : Nat) (at_ : row < i.prefixes.size)
    (within : p.line < i.doc.rows.size)
    (last : ∀ j (h : j < i.prefixes.size), i.prefixes[j].1 ≤ p.line + 1 ↔ j ≤ row) :
    i.familyAt p = i.families.getD i.prefixes[row].2 {} := by
  have cut : Vive.Analysis.partitionPoint i.prefixes (fun pair => pair.1 ≤ p.line + 1) = row + 1 :=
    Vive.Analysis.partitionPoint_eq (by omega) (by intro j h; simp; have := last j h; omega)
  simp [Index.familyAt, cut, Nat.not_le.mpr within, getElem!_pos i.prefixes row at_]

theorem scope (i : Index) (p : Position) (key : String) :
    (i.scope p)[key]? = (latest p key i.locals.toList <|> ((i.familyAt p)[key]? <|> i.globals[key]?)) := by
  unfold Index.scope
  rw [←Array.foldl_toList]
  rw [←HashMaps.lookup_union]
  exact names _ _

/-- Single-name lookup agrees with the complete lexical scope. -/
theorem visible_eq_scope (i : Index) (p : Position) : i.visible? p = ((i.scope p)[·]?) := by
  funext key
  rw [scope]
  unfold Index.visible? latest applicable
  rw [Array.findRev?_eq_find?_reverse,←Array.find?_toList,Array.toList_reverse]
  simp only [Bool.and_comm]

/-- Reference lookup can narrow a word's shadowing candidates once
    for all its occurrences. This preserves the cursor's answer. -/
theorem visible_withLocalNames (i : Index) (names : Std.HashSet String) (hit : names.contains key) :
    (i.withLocalNames names).visible? p key = i.visible? p key := by
  simp only [Index.withLocalNames,Index.visible?,Array.findRev?_eq_find?_reverse,←Array.filter_reverse,Array.find?_filter]
  congr 4
  funext b
  by_cases same : b.symbol.name = key <;> simp [same,hit]

/-- With no local of this name, declaration lookup at a call site
    preserves the global even when the enclosing scope contains slots. -/
theorem token_global (i : Index) (p : Position) (key : String)
    (no : latest p key i.locals.toList = none) (noAlias : (i.familyAt p)[key]? = none)
    (found : i.globals[key]? = some s) :
    i.tokenScope p t key ((i.scope p)[·]?) key = some s := by
  have selected : (i.scope p)[key]? = some s := by rw [scope,no,noAlias,found];rfl
  have absent : i.locals.toList.reverse.find? (applicable p key) = none := Option.map_eq_none.mp no
  have empty (k : Lean.Lsp.SymbolKind) : i.locals.findRev? (fun b =>
      b.symbol.kind == k && b.symbol.name == key && contains b.scope p) = none := by
    rw [Array.findRev?_eq_find?_reverse,←Array.find?_toList,Array.toList_reverse,List.find?_eq_none]
    intro b mem hit
    apply (List.find?_eq_none.mp absent b mem)
    simp only [Bool.and_eq_true] at hit
    simp [applicable,hit.1.2,hit.2]
  have ordinary : i.numericType p t key = false := by simp [Index.numericType,noAlias]
  simp only [Index.tokenScope,ordinary,selected,Index.callee?,Index.authoredCall?,Index.localKind?,empty,noAlias,found]
  by_cases call : (s.kind == .function) = true <;> simp [Option.filter,call]

end Navigation

end ViveProofs.Diagnostics.Editor
