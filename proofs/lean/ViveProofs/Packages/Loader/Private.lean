-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Scope

/-! Private definition-site and editor references use the file and label
    of an admitted private worker. -/
namespace ViveProofs.Packages.Loader
open Vive.Compiler.Package (Member PrivateNames privateNames linkedTemplates)

structure Linked (id : String × String) (name : String) (member : Member) : Prop where
  private_ : member.signature.isPrivate
  source : (member.signature.origin,member.signature.sourceName) = id
  worker : member.signature.name = name

private def add (tab : PrivateNames) (m : Member) :=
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

theorem linked {id : String × String} {name : String} (hit : (privateNames xs)[id]? = some name) : ∃ m ∈ xs, Linked id name m := by
  rcases from_list xs hit with sel|empty
  · exact sel
  simp at empty

/-- A linked template target is a checked member or the private authored
    signature of a slice. Both retain the exact name and defining file. -/
theorem template_worker (u : Vive.Compiler.Package.Unit) {id : String × String}
    (selected : (privateNames u.templateMembers)[id]? = some name) :
    ∃ m, Linked id name m ∧ (m ∈ u.members ∨ ∃ s ∈ u.slices, s.source.isPrivate ∧ m.signature = s.source) := by
  obtain ⟨m,h,origin⟩ := linked selected
  refine ⟨m,origin,?_⟩
  simp only [Vive.Compiler.Package.Unit.templateMembers] at h
  split at h
  · exact .inl h
  rcases List.mem_append.mp h with here | chosen
  · exact .inl here
  unfold Vive.Compiler.Package.sliceMembers at chosen
  split at chosen
  · simp at chosen
  obtain ⟨s,mem,hit⟩ := List.mem_filterMap.mp chosen
  obtain ⟨mem,private_⟩ := List.mem_filter.mp mem
  obtain ⟨name,_,get⟩ := Option.bind_eq_some.mp hit
  obtain ⟨worker,_,made⟩ := Option.bind_eq_some.mp get
  cases Option.some.inj made
  exact .inr ⟨s,mem,private_,rfl⟩

theorem link_or_retain (xs : List Member) (file name : String) :
    let target := (privateNames xs).getD (file,name) name
    target = name ∨ ∃ m ∈ xs, Linked (file,name) target m := by
  dsimp only
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases get : (privateNames xs)[(file,name)]? with
  | none => exact .inl rfl
  | some id => exact .inr (linked get)

theorem template_origin (hit : (file,scope) ∈ linkedTemplates scopes xs) :
    ∃ original, (file,original) ∈ scopes ∧
      scope.templates = original.templates ∧ scope.nominals = original.nominals ∧
      (scope = original ∨
        let link := fun (_ n : String) => (privateNames xs).getD (file,n) n
        scope.procedures = original.procedures.map link ∧ scope.methods = original.methods.map link ∧
          scope.inherent = original.inherent.map (fun _ methods => methods.map link)) := by
  unfold linkedTemplates at hit
  simp only [Id.run,pure] at hit
  split at hit
  · exact ⟨scope,hit,rfl,rfl,.inl rfl⟩
  split at hit
  · exact ⟨scope,hit,rfl,rfl,.inl rfl⟩
  obtain ⟨⟨src,original⟩,mem,eq⟩ := List.mem_map.mp hit
  cases eq
  exact ⟨original,mem,rfl,rfl,.inr ⟨rfl,rfl,rfl⟩⟩

end ViveProofs.Packages.Loader
