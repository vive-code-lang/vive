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

theorem defining_header (hit : r.declarations[symbol]? = some (line,proc)) :
    ∃ d ∈ r.frames, d.isPrivate = false ∧ d.header = line ∧
      d.procedure = some proc ∧ Source.Targets.name proc.name = symbol := by
  unfold SignatureRequest.declarations at hit
  have original := (inserted _ {} hit).resolve_right (by simp)
  obtain ⟨d,member,match_⟩ := List.mem_filterMap.mp original
  cases visible : d.isPrivate <;> simp [guard,failure,visible] at match_
  obtain ⟨p,body,found⟩ := Option.bind_eq_some.mp match_
  cases found
  exact ⟨d,member,visible,rfl,body,rfl⟩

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
    (line : Source.Line) (proc : Source.Procedure) :=
  e.source ∈ ms ∧ e.source.package = r.identity ∧ e.source.core[e.localName]? = some e.symbol ∧
    r.entry.all (· == e.name) ∧ r.declarations[e.symbol]? = some (line,proc)

theorem selected_iff : (e,line,proc) ∈ r.selected ms ↔ Chosen r ms e line proc := by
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

theorem display_origin (done : SignatureRequest.display types e line proc = .ok i) :
    i.name = e.name ∧ i.scope = "package" ∧ i.public_ ∧
      i.file = line.file.getD "<source>" ∧ i.line = line.number ∧ i.column = line.column := by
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

def Produced (r : SignatureRequest) (ms : List Interface)
    (types : Std.HashMap String Surface.Frame.TypeNames) (i : SignatureInfo) :=
  ∃ e line p, Chosen r ms e line p ∧ SignatureRequest.display types[e.source.origin]! e line p = .ok i

/-- The display uses one shared nominal spelling table per publishing module. -/
theorem frame_rows (done : r.frameInfos ms = .ok infos) :
    ∃ types, ∀ i, i ∈ infos ↔ Produced r ms types i := by
  let entries := r.selected ms
  let sources := Std.HashMap.ofList (entries.map fun (e,_) => (e.source.origin,e.source))
  let types := sources.map fun _ m => r.retainedNames.insertMany (frameTypeNames (signatureScope r.identity ms) (some m))
  change entries.mapM (fun (e,line,p) => SignatureRequest.display types[e.source.origin]! e line p) = .ok infos at done
  refine ⟨types,fun i => ?_⟩
  rw [Core.Result.mapM_mem_iff done]
  simp only [entries,Prod.exists,selected_iff,Produced]

theorem Produced.matches (h : Produced r ms types i) : r.entry.all (· == i.name) := by
  obtain ⟨_,_,_,⟨_,_,_,match_,_⟩,done⟩ := h
  rw [(display_origin done).1]
  exact match_

/-- A template can come from a dependency, but every displayed name
    and import path belongs to the requested package. -/
theorem template_origin (ok : r.forms ms = .ok rows) (hit : row ∈ rows) :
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

end ViveProofs.Signatures
