-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Signature
import Vive.Core.Result.Lists
import ViveProofs.Signatures.Exports

namespace ViveProofs.Signatures
open Vive Vive.Surface.Package Vive.Surface.Driver
open Vive.Compiler.Package (SignatureRequest)

private theorem inserted (rows : List (String × α)) (table : Std.HashMap String α)
    (hit : (table.insertMany rows)[key]? = some value) :
    (key,value) ∈ rows ∨ table[key]? = some value := by
  induction rows generalizing table with
  | nil => exact .inr (by simpa using hit)
  | cons row rows ih =>
    obtain ⟨name,v⟩ := row
    rw [Std.HashMap.insertMany_cons] at hit
    rcases ih _ hit with later|prior
    · exact .inl (List.mem_cons_of_mem _ later)
    rw [Std.HashMap.getElem?_insert] at prior
    by_cases h : name = key
    · subst name
      obtain rfl : v = value := by simpa using prior
      exact .inl List.mem_cons_self
    · exact .inr (by simpa [h] using prior)

variable {r : SignatureRequest} {ms : List Interface}

theorem defining_header (hit : r.declarations[symbol]? = some h) :
    ∃ bindings rows, (bindings,rows) ∈ r.headers ∧ h.names = .ofList bindings ∧
      ∃ d ∈ rows, d.isPrivate = false ∧ d.header = h.line ∧
        d.procedure = some h.procedure ∧ Source.Targets.name h.procedure.name = symbol := by
  unfold SignatureRequest.declarations at hit
  have original := (inserted _ {} hit).resolve_right (by simp)
  obtain ⟨⟨bindings,rows⟩,file,entry⟩ := List.mem_flatMap.mp original
  obtain ⟨d,member,match_⟩ := List.mem_filterMap.mp entry
  cases visible : d.isPrivate <;> simp [guard,failure,visible] at match_
  obtain ⟨p,body,found⟩ := Option.bind_eq_some.mp match_
  cases found
  exact ⟨bindings,rows,file,rfl,d,member,visible,rfl,body,rfl⟩

theorem worker_origin (hit : r.worker? d = some (key,name,p)) :
    r.entry = some key ∧ d.procedure = some p ∧
    name = Identifier.short (d.sourceName?.getD (Source.Targets.name p.name)) ∧
    ∃ file path, r.issuer = some file ∧ file.dropPrefix? (r.identity ++ "/") = some path ∧
      key = path.toString ++ "#" ++ name := by
  unfold SignatureRequest.worker? at hit
  obtain ⟨proc,found,more⟩ := Option.bind_eq_some.mp hit
  obtain ⟨file,source,more⟩ := Option.bind_eq_some.mp more
  obtain ⟨path,root,more⟩ := Option.bind_eq_some.mp more
  let label := Identifier.short (d.sourceName?.getD (Source.Targets.name proc.name))
  let selector := path.toString ++ "#" ++ label
  change (guard (r.entry == some selector) >>= fun _ => some (selector,label,proc)) = some (key,name,p) at more
  cases choice : r.entry == some selector <;> simp [guard,failure,choice] at more
  obtain ⟨rfl,rfl,rfl⟩ := more
  exact ⟨eq_of_beq choice,found,rfl,file,path,source,root,rfl⟩

def Chosen (r : SignatureRequest) (ms : List Interface) (e : ExportedName)
    (h : SignatureRequest.Header) :=
  e.source ∈ ms ∧ e.source.package = r.identity ∧ e.source.core[e.localName]? = some e.symbol ∧
    r.entry.all (· == e.name) ∧ r.declarations[e.symbol]? = some h

theorem selected_iff : (e,h) ∈ r.selected ms ↔ Chosen r ms e h := by
  simp only [SignatureRequest.selected,List.mem_filterMap]
  constructor
  · rintro ⟨key,pub,row⟩
    cases select : r.entry.all (· == key.name) <;> simp [select,guard,failure] at row
    obtain ⟨_,hit,equal⟩ := Option.bind_eq_some.mp row
    cases equal
    obtain ⟨known,root,symbol⟩ := (exported_iff _).mp pub
    exact ⟨known,root,symbol,select,hit⟩
  · rintro ⟨known,root,symbol,select,hit⟩
    refine ⟨e,(exported_iff _).mpr ⟨known,root,symbol⟩,?_⟩
    simp [guard,select,hit]

theorem display_origin (done : SignatureRequest.display types e h = .ok i) :
    i.name = e.name ∧ i.scope = "package" ∧ i.public_ ∧
      i.file = h.line.file.getD "<source>" ∧ i.line = h.line.number ∧ i.column = h.line.column := by
  obtain ⟨⟨name,c⟩,bound,printed⟩ := Core.Result.bind_ok done
  unfold Surface.Frame.Callable.ofProcedure at bound
  dsimp only at bound
  split at bound
  all_goals
    obtain ⟨d,_,checked⟩ := Core.Result.bind_ok bound
    obtain ⟨_,_,declared⟩ := Core.Result.bind_ok checked
    cases declared
    cases printed
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def Produced (r : SignatureRequest) (ms : List Interface) (i : SignatureInfo) :=
  ∃ e header, Chosen r ms e header ∧ SignatureRequest.display ((r.displayTypes ms).get.lookup e.source) e header = .ok i

/-- Each selected alias uses the type spellings of its publishing module. -/
theorem frame_rows (done : r.frameInfos ms (r.displayTypes ms) = .ok infos) :
    ∀ i, i ∈ infos ↔ Produced r ms i := by
  intro i
  unfold SignatureRequest.frameInfos at done
  rw [Core.Result.mapM_mem_iff done]
  simp only [Prod.exists,selected_iff,Produced]

theorem Produced.matches (h : Produced r ms i) : r.entry.all (· == i.name) := by
  obtain ⟨_,_,⟨_,_,_,match_,_⟩,done⟩ := h
  rw [(display_origin done).1]
  exact match_

/-- A template can come from a dependency, but every displayed name
    and import path belongs to the requested package. -/
theorem template_origin (ok : r.forms ms (r.displayTypes ms) = .ok rows) (hit : row ∈ rows) :
    ∃ (defs : Templates) (e : ExportedName) (label : String), Compiler.Package.readTemplates r.templates = .ok defs ∧
      (e.symbol,row.family) ∈ defs ∧ row.family.exported ∧ !row.family.assembly ∧
      e.source ∈ ms ∧ e.source.package = r.identity ∧ e.source.exports.templates[e.localName]? = some e.symbol ∧
      Source.templateName? e.localName row.family = some label ∧ row.name = {e with localName := label}.name ∧
      row.scope = "package" ∧ row.imported? = some e.source.qualifiedName ∧ r.entry.all (· == row.name) := by
  obtain ⟨defs,read,done⟩ := Core.Result.bind_ok ok
  cases Except.ok.inj done
  obtain ⟨e,published,got⟩ := List.mem_filterMap.mp hit
  obtain ⟨m,root,key⟩ := (exported_iff _).mp published
  obtain ⟨f,found,more⟩ := Option.bind_eq_some.mp got
  have member := (inserted _ {} found).resolve_right (by simp)
  cases yes : f.exported && !f.assembly <;> simp [guard,failure,yes] at more
  obtain ⟨label,name,more⟩ := Option.bind_eq_some.mp more
  cases wanted : r.entry.all (· == {e with localName := label}.name) <;> simp [guard,failure,wanted] at more
  cases more
  obtain ⟨pub,ordinary⟩ := Bool.and_eq_true_iff.mp yes
  exact ⟨defs,e,label,read,member,pub,ordinary,m,root,key,name,rfl,rfl,rfl,wanted⟩

/-- A reported public lender resolves through the same defining worker and
    header as the procedure, including the implementation's place names. -/
theorem defining_lender (hit : r.declarations[symbol]? = some h)
    (checked : h.lenders? = some names) (lender : names[slot]? = some root) :
    ∃ bindings rows, (bindings,rows) ∈ r.headers ∧ ∃ d ∈ rows,
      d.header = h.line ∧ d.procedure = some h.procedure ∧
      ∃ pairs, (symbol,pairs) ∈ r.loanRoots.getD [] ∧
        ∃ localSlot localRoot, (localSlot,localRoot) ∈ pairs ∧
          let labels := Std.HashMap.ofList d.sourceSlots
          labels.getD localSlot localSlot = slot ∧ labels.getD localRoot localRoot = root := by
  unfold SignatureRequest.declarations at hit
  have original := (inserted _ {} hit).resolve_right (by simp)
  obtain ⟨⟨bindings,rows⟩,file,entry⟩ := List.mem_flatMap.mp original
  obtain ⟨d,member,match_⟩ := List.mem_filterMap.mp entry
  cases visible : d.isPrivate <;> simp [guard,failure,visible] at match_
  obtain ⟨p,body,found⟩ := Option.bind_eq_some.mp match_
  cases found
  let labels := Std.HashMap.ofList d.sourceSlots
  let rename := fun (pair : String × String) =>
    (labels.getD pair.1 pair.1, labels.getD pair.2 pair.2)
  change ((Std.HashMap.ofList (r.loanRoots.getD []))[Source.Targets.name p.name]?).bind
    (fun ps => some (Std.HashMap.ofList (ps.map rename))) = some names at checked
  obtain ⟨pairs,indexed,approved⟩ := Option.bind_eq_some.mp checked
  cases approved
  have declared := (inserted _ {} indexed).resolve_right (by simp)
  have named := (inserted _ {} lender).resolve_right (by simp)
  obtain ⟨⟨a,b⟩,part,mapped⟩ := List.mem_map.mp named
  exact ⟨bindings,rows,file,d,member,rfl,body,pairs,declared,a,b,part,
    congrArg Prod.fst mapped,congrArg Prod.snd mapped⟩

/-- Every eligible slot receives its exact lender. -/
theorem lender_added {sig : Source.Signature} {roots : Std.HashMap String String} {i : Nat}
    (at_ : sig.entry[i]? = some (.slot f)) (type_ : f.type = some ty)
    (omitted : ty.contains '@' = false) (loan : roots[f.name]? = some root) :
    (withLenders sig roots).entry[i]? = some (.slot {f with type := some (ty ++ "@" ++ root)}) := by
  simp [withLenders,Id.run,List.getElem?_map,at_,loan,type_,omitted]

/-- At a changed position, only the type spelling gains the matching
    lender. Written origins and non-slot entries stay intact. -/
theorem lender_update {sig : Source.Signature} {roots : Std.HashMap String String} {i : Nat}
    (changed : (withLenders sig roots).entry[i]? ≠ sig.entry[i]?) :
    ∃ (f : Source.Formal) (ty root : String),
      sig.entry[i]? = some (.slot f) ∧ f.type = some ty ∧ ty.contains '@' = false ∧
      roots[f.name]? = some root ∧
      (withLenders sig roots).entry[i]? = some (.slot {f with type := some (ty ++ "@" ++ root)}) := by
  simp only [withLenders, List.getElem?_map, Id.run] at changed ⊢
  cases field : sig.entry[i]? with
  | none => simp [field] at changed
  | some slot =>
    cases slot with
    | group _ | capability _ => simp [field] at changed
    | slot f =>
      cases lender : roots[f.name]? with
      | none => simp [field, lender] at changed
      | some root =>
        cases spell : f.type with
        | none => simp [field, lender, spell] at changed
        | some ty =>
          cases has : ty.contains '@' with
          | true => simp [field, lender, spell, has] at changed
          | false =>
            exact ⟨f,ty,root,rfl,spell,has,lender,by simp [lender,spell,has]⟩

end ViveProofs.Signatures
