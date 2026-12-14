-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.FileNames
import Vive.Surface.Frame.CallScope.Views
import ViveProofs.CoreSyntax.Physical.Bytes.Collection

namespace ViveProofs.CoreSyntax.Import
open Vive.Core (ByteFields)
open Vive.Source (FileNames)
open Std (HashMap)
open Physical.Bytes (Collection)

/-- An alias can move the access to another lexical site without
    changing the selected layout. -/
theorem alias_layout (s : Vive.Surface.Frame.Callables) (alias key : Vive.Surface.Token) :
    s.layoutName? (alias.fieldAlias key) = s.layoutName? key := rfl

theorem alias_selection (s : Vive.Surface.Frame.Callables) (alias key : Vive.Surface.Token) :
    s.byteSelection? ty (alias.fieldAlias key) = s.byteSelection? ty key := rfl

/-- An uncaptured selector has exactly the issuer's lookup, including
    absence when only the caller has a declaration at this name. -/
theorem issuer_layout (s : Vive.Surface.Frame.Callables) (key : Vive.Surface.Token)
    (active : s.aliases.isEmpty = false) (origin : key.fieldOrigin = (site,none))
    (scope : s.scopeAt? site = some issuer) :
    s.layoutName? key = issuer.nominals[key.text]? := by
  simp [Vive.Surface.Frame.Callables.layoutName?,active,origin,scope]

/-- A linked module retains exactly the lexical labels of wire declarations. -/
theorem linked_wire {ns : FileNames} (linked : ns.link m s = .ok out) :
    (label,key) ∈ out.byteNames?.getD [] ↔ ns.nominals[label]? = some key ∧ (s.byteDeclaration? key).isSome := by
  unfold FileNames.link at linked
  cases run : m.declarations.mapM (ns.linkDeclaration s) <;> rw [run] at linked
  · contradiction
  cases Except.ok.inj linked
  simp only [Option.getD_some,Vive.Surface.Frame.Callables.byteDeclaration?,←HashMap.contains_eq_isSome_getElem?]
  split
  · rename_i empty
    simp [HashMap.contains_of_isEmpty empty]
  rw [HashMap.fold_eq_foldl_toList,←HashMap.mem_toList_iff_getElem?_eq_some]
  let add := fun out (pair : String × String) => if s.byteLayouts.contains pair.2 then pair::out else out
  have aux (rows out : List (String × String)) : (label,key) ∈ rows.foldl add out ↔
      (label,key) ∈ out ∨ (label,key) ∈ rows ∧ s.byteLayouts.contains key := by
    induction rows generalizing out with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih]
      by_cases eq : (label,key) = x
      · subst x
        by_cases found : s.byteLayouts.contains key <;> simp [add,found]
      · simp only [List.mem_cons,eq,false_or,add]
        split <;> simp [eq]
  simpa only [List.not_mem_nil,false_or] using aux ns.nominals.toList []

private theorem layout_key (h : Collection lines rows) :
    (HashMap.ofList (rows.map fun d => (d.name,d)))[key]? = some original ↔
      original ∈ rows ∧ original.name = key := by
  let pairs := rows.map fun x => (x.name,x)
  have unique : pairs.Pairwise (fun a b => (a.1 == b.1) = false) := by
    simpa [pairs,List.Nodup,List.pairwise_map] using h.names
  have pick (o : ByteFields) (p : o ∈ rows) : (HashMap.ofList pairs)[o.name]? = some o :=
    HashMap.getElem?_ofList_of_mem (beq_self_eq_true _) unique (List.mem_map.mpr ⟨o,p,rfl⟩)
  constructor
  · intro hit
    have mem : key ∈ HashMap.ofList pairs := by
      rw [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,hit]
      rfl
    obtain ⟨x,in_,rfl⟩ : ∃ x ∈ rows, x.name = key := by
      simpa [pairs,Function.comp_def] using HashMap.mem_ofList.mp mem
    rw [←Option.some.inj ((pick x in_).symm.trans hit)]
    exact ⟨in_,rfl⟩
  · rintro ⟨p,rfl⟩
    exact pick _ p

/-- A checked layout is visible through a selected label precisely when
    both indexes resolve it. Only the label changes. The extent, fields
    and their order are those of the unique physical declaration. -/
theorem visible_wire (h : Collection lines rows) {ns : FileNames} (linked : ns.link m s = .ok out) :
    d ∈ ByteFields.visible rows (out.byteNames?.getD []) ↔
      ∃ x ∈ rows, ns.nominals[d.name]? = some x.name ∧ (s.byteDeclaration? x.name).isSome ∧
        d = {x with name := d.name} := by
  rw [ByteFields.visible,List.mem_filterMap]
  constructor
  · rintro ⟨⟨label,key⟩,visible,hit⟩
    obtain ⟨x,found,rfl⟩ := Option.map_eq_some'.mp hit
    obtain ⟨mem,rfl⟩ := (layout_key h).mp found
    obtain ⟨id,wire⟩ := (linked_wire linked).mp visible
    exact ⟨x,mem,id,wire,rfl⟩
  · rintro ⟨x,mem,id,wire,eq⟩
    exact ⟨(d.name,x.name),(linked_wire linked).mpr ⟨id,wire⟩,
      Option.map_eq_some'.mpr ⟨x,(layout_key h).mpr ⟨mem,rfl⟩,eq.symm⟩⟩

end ViveProofs.CoreSyntax.Import
