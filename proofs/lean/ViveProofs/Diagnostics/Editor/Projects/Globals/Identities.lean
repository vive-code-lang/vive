-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Globals.Keys

/-! A private catalog entry uses the exact identity of a published worker with matching original source name and owning file. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Globals
open Vive.Editor

open Vive.Compiler.Package (Member)

structure Linked (id : String × String) (name : String) (member : Member) : Prop where
  private_ : member.signature.isPrivate
  source : (member.signature.origin,member.signature.sourceName) = id
  worker : member.signature.name = name

private def add (tab : Project.PrivateNames) (m : Member) :=
  let p := m.signature
  if p.isPrivate then tab.insert (p.origin,p.sourceName) p.name else tab

private theorem put {id : String × String} {name : String} (hit : (add tab m)[id]? = some name) :
    Linked id name m ∨ tab[id]? = some name := by
  unfold add at hit
  by_cases hidden : m.signature.isPrivate
  · simp only [hidden,↓reduceIte,Std.HashMap.getElem?_insert] at hit
    split at hit
    · rename_i eq
      exact .inl ⟨hidden,eq_of_beq eq,Option.some.inj hit⟩
    · exact .inr hit
  exact .inr (by simpa [hidden] using hit)

private theorem from_list {id : String × String} {name : String} (xs : List Member) (hit : (xs.foldl add tab)[id]? = some name) :
    (∃ m ∈ xs, Linked id name m) ∨ tab[id]? = some name := by
  induction xs generalizing tab with
  | nil => exact .inr hit
  | cons m xs ih =>
    rcases ih hit with ⟨who,mem,sel⟩|prior
    · exact .inl ⟨who,List.mem_cons_of_mem _ mem,sel⟩
    rcases put prior with here|old
    · exact .inl ⟨m,List.mem_cons_self,here⟩
    · exact .inr old

theorem linked {id : String × String} {name : String} (hit : (Project.privateNames xs)[id]? = some name) : ∃ m ∈ xs, Linked id name m := by
  rcases from_list xs hit with sel|empty
  · exact sel
  simp at empty

theorem Entry.worker (e : Entry (Project.privateNames xs) doc d p k s) (hidden : d.isPrivate) :
    ∃ m ∈ xs, Linked (d.header.file.getD "",d.sourceName?.getD e.ident) k m :=
  linked (by simpa [key,hidden] using e.identity)

end Projects.Globals

end ViveProofs.Diagnostics.Editor
