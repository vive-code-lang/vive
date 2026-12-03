-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Layouts.Catalog

/-! Observe a declaration index through its ordered writes.
    The same argument applies to signatures, names and host fields. -/
namespace ViveProofs.CoreSyntax.Layouts.Index
open Vive.Frontend.Layouts (foldDeclarations)
open Vive.Source (Declaration Module)

abbrev Entry := String × Declaration

def entries (ms : List Module) : List Entry :=
  ms.flatMap fun m => m.declarations.toList.map (m.file.getD "", ·)

theorem authored : (file,d) ∈ entries ms ↔ ∃ m ∈ ms, file = m.file.getD "" ∧ d ∈ m.declarations.toList := by
  simp only [entries,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨m,mem,_,has,eq,rfl⟩; exact ⟨m,mem,eq.symm,has⟩
  · rintro ⟨m,mem,rfl,has⟩; exact ⟨m,mem,d,has,rfl,rfl⟩

theorem fold_entries (ms : List Module) (visit : String → σ → Declaration → σ) (s : σ) :
    foldDeclarations ms visit s = (entries ms).foldl (fun acc e => visit e.1 acc e.2) s := by
  induction ms generalizing s with
  | nil => rfl
  | cons h t ih =>
    unfold entries
    rw [List.flatMap_cons,List.foldl_append,List.foldl_map]
    simp only [Array.foldl_toList]
    exact ih _

def bindings (ms : List Module) (data_ : String → Declaration → List α) :=
  (entries ms).flatMap (fun e => data_ e.1 e.2)

theorem contributed : item ∈ bindings ms data_ ↔ ∃ m ∈ ms, ∃ d ∈ m.declarations.toList, item ∈ data_ (m.file.getD "") d := by
  constructor
  · intro yes
    obtain ⟨⟨file,d⟩,decl,found⟩ := List.mem_flatMap.mp yes
    obtain ⟨m,mm,rfl,dd⟩ := authored.mp decl
    exact ⟨m,mm,d,dd,found⟩
  · rintro ⟨m,mm,d,dd,yes⟩
    exact List.mem_flatMap.mpr ⟨(_,d),authored.mpr ⟨m,mm,rfl,dd⟩,yes⟩

variable [BEq α] [LawfulBEq α]
def latest (ws : List (α × β)) (k : α) := ws.reverse.lookup k

def Last (ws : List (α × β)) (k : α) (v : β) :=
  ∃ before after, ws = before ++ (k,v) :: after ∧ ∀ pair ∈ after, k ≠ pair.1

theorem latest_iff : latest ws (k : α) = some v ↔ Last ws k v := by
  rw [latest,List.lookup_eq_some_iff]
  constructor
  · rintro ⟨xs,ys,together,no⟩
    refine ⟨ys.reverse,xs.reverse,?_,?_⟩
    · simpa using congrArg List.reverse together
    · simpa using no
  · rintro ⟨xs,ys,rfl,no⟩
    exact ⟨ys.reverse,xs.reverse,by simp,by simpa using no⟩

theorem latest_mem (h : latest ws (k : α) = some v) : (k,v) ∈ ws := by
  obtain ⟨_,_,rfl,_⟩ := latest_iff.mp h
  simp

@[simp] theorem latest_append (xs ys : List (α × β)) (k : α) :
    latest (xs ++ ys) k = (latest ys k).or (latest xs k) := by simp [latest,List.lookup_append]

theorem lookup_many [Hashable α] [LawfulHashable α] (c : Std.HashMap α β) (ws : List (α × β)) (k : α) :
    (c.insertMany ws)[k]? = (latest ws k).or c[k]? := by
  induction ws generalizing c with
  | nil => simp [latest]
  | cons h t ih =>
    obtain ⟨j,v⟩ := h
    rw [Std.HashMap.insertMany_cons,ih,show (j,v)::t = [(j,v)]++t from rfl,latest_append]
    rw [Std.HashMap.getElem?_insert]
    by_cases e : k = j
    · subst k; cases latest t j <;> simp [latest]
    · cases latest t k <;> simp [latest,List.lookup_cons,e,Ne.symm e,show (k == j) = false by simpa]

theorem observes (visit : String → σ → Declaration → σ) (data_ : String → Declaration → List (α × β))
    (read : σ → Option β) (k : α) (ms : List Module) (init : σ)
    (step : ∀ f d c, read (visit f c d) = (latest (data_ f d) k).or (read c)) (start : read init = none) :
    read (foldDeclarations ms visit init) = latest (bindings ms data_) k := by
  rw [fold_entries]
  have run (es : List Entry) (s : σ) :
      read (es.foldl (fun acc e => visit e.1 acc e.2) s) =
        (latest (es.flatMap (fun e => data_ e.1 e.2)) k).or (read s) := by
    induction es generalizing s with
    | nil => rfl
    | cons e tail ih =>
      simp only [List.foldl_cons,ih,List.flatMap_cons,latest_append,step]
      cases latest (tail.flatMap _) k <;> rfl
  rw [run,start]
  simp [bindings]

end ViveProofs.CoreSyntax.Layouts.Index

