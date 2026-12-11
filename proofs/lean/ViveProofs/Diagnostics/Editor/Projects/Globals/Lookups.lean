-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Project

/-! Package-local resolution uses the selected canonical source and the exact identity of its private worker. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Globals
open Vive.Editor

open Vive.Compiler.Package (Member)

structure Own (doc : Document) (img : PackageImage) (p : Proc) (n : String) (s : Symbol) : Prop where
  hidden : p.isPrivate
  owner : ∃ source, img.docs[p.origin]? = some source ∧ source.path = doc.path
  ident : Vive.Identifier.short p.sourceName = n
  catalog : img.symbols[p.name]? = some s

theorem owns_iff : Project.ownsProcedure doc img p ↔ ∃ source, img.docs[p.origin]? = some source ∧ source.path = doc.path := by
  unfold Project.ownsProcedure
  cases img.docs[p.origin]? <;> simp

theorem header_iff : Project.privateHeader? doc img p = some (n,s) ↔ Own doc img p n s := by
  constructor
  · intro hit
    simp [Project.privateHeader?,guard,Option.bind_eq_some,owns_iff] at hit
    exact ⟨hit.1.1,hit.1.2,hit.2.2,hit.2.1⟩
  · intro own_
    simp [Project.privateHeader?,guard,own_.hidden,owns_iff.mpr own_.owner,own_.ident,own_.catalog]

def localEntry (doc : Document) (img : PackageImage) (k : String) (m : Member) :=
  (Project.privateHeader? doc img m.signature).bind fun (n,s) => if n = k then some s else none

theorem local_iff : localEntry doc img k m = some s ↔ Own doc img m.signature k s := by
  rw [←header_iff]
  unfold localEntry
  cases Project.privateHeader? doc img m.signature with
  | none => simp
  | some a => obtain ⟨n,v⟩ := a;by_cases eq : n = k <;> simp [eq]

def last (doc : Document) (img : PackageImage) (k : String) := img.unit.members.reverse.findSome? (localEntry doc img k)

theorem supplied (h : last doc img k = some s) : ∃ m ∈ img.unit.members, Own doc img m.signature k s := by
  obtain ⟨m,mem,hit⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨m,List.mem_reverse.mp mem,local_iff.mp hit⟩

private def insert (doc : Document) (img : PackageImage) (tab : Symbols) (m : Member) :=
  if let some (n,s) := Project.privateHeader? doc img m.signature then tab.insert n s else tab

private theorem put (doc : Document) (img : PackageImage) (tab : Symbols) (m : Member) (k : String) :
    (insert doc img tab m)[k]? = (localEntry doc img k m <|> tab[k]?) := by
  unfold insert localEntry
  cases Project.privateHeader? doc img m.signature with
  | none => rfl
  | some pair => obtain ⟨n,v⟩ := pair; by_cases eq : n = k <;> simp [Std.HashMap.getElem?_insert,eq]

private theorem loop (xs : List Member) (tab : Symbols) :
    (xs.foldl (insert doc img) tab)[k]? = (xs.reverse.findSome? (localEntry doc img k) <|> tab[k]?) := by
  induction xs generalizing tab with
  | nil => rfl
  | cons m xs ih =>
    rw [List.foldl_cons,ih,put,List.reverse_cons,List.findSome?_append]
    cases xs.reverse.findSome? (localEntry doc img k) <;> cases h : localEntry doc img k m <;> simp [h]

/-- Exact private precedence. An unrelated source file can never
    supply an entry through this pass. -/
theorem precedence (idx : Index) (img : PackageImage) (key : String) :
    (Project.privateHeaders idx img).globals[key]? = (last idx.doc img key <|> idx.globals[key]?) := loop _ _

end Projects.Globals

end ViveProofs.Diagnostics.Editor
