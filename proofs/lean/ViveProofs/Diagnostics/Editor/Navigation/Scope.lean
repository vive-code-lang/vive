-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Index

/-! Lexical lookup at a cursor chooses the last eligible local before consulting globals. -/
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

/-- The last matching visible local shadows the global entry. -/
theorem scope (i : Index) (p : Position) (key : String) :
    (i.scope p)[key]? = (latest p key i.locals.toList <|> i.globals[key]?) := by
  unfold Index.scope
  rw [←Array.foldl_toList]
  exact names _ _


/-- Cursor lookup and completion agree, including shadowed bindings. -/
theorem visible_eq_scope (i : Index) (p : Position) : i.visible? p = ((i.scope p)[·]?) := by
  funext key
  rw [scope]
  unfold Index.visible? latest applicable
  rw [Array.findRev?_eq_find?_reverse,←Array.find?_toList,Array.toList_reverse]
  simp only [Bool.and_comm]

end Navigation

end ViveProofs.Diagnostics.Editor
