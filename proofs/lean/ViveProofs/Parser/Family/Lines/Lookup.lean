-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Templates
import ViveProofs.Parser.Family.Lookup.Expand
import ViveProofs.Codes.Lookup.Producer.Rows

/-! Generated search tables and the instantiated standard lookup
    family occupy one physical line per emitted row. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines
open CoreSyntax.Unicode (Sentence)
open Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup (tables)
open Lookup (actuals renderAll Library)

private theorem sentence (src : Sentence cs ws) (line : '\n' ∉ cs) : Written ws := by
  induction src with
  | eof | comment => simp [Written]
  | gap _ _ ih => exact ih (fun m => line (.tail _ m))
  | left _ ih => exact List.forall_mem_cons.mpr ⟨(by decide : Single "("),ih (fun m => line (.tail _ m))⟩
  | right _ ih => exact List.forall_mem_cons.mpr ⟨(by decide : Single ")"),ih (fun m => line (.tail _ m))⟩
  | word first _ ih =>
    rw [first.split] at line
    simp only [List.mem_append,not_or] at line
    exact List.forall_mem_cons.mpr ⟨line.1,ih line.2⟩

theorem words (h : Single s) : Written (Vive.Source.tokens s) := sentence ((CoreSyntax.Unicode.tokens_iff _).mp rfl) h

private theorem decimal_list (ns : List Nat) : Written (ns.map toString) := by
  intro s mem
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp mem
  exact number n

private theorem column (c : Render.Column) (group : Single c.group) : Written c.lines := by
  have table : Single c.name := (group.append (by decide : Single "_")).append (name (Render.suffix_name c.field))
  have width := name (Render.width_name c.table.width)
  have safe : Written ["private","table",c.name,CoreSyntax.Physical.Tables.spelling c.table.width] := by
    simp [Written,table,width]
    decide
  have title : Single c.header := c.header_eq ▸ safe.join (by decide : Single " ")
  have body : Single (Render.text c.ns) :=
    (by decide : Single "  ").append ((decimal_list c.ns).join (by decide : Single " "))
  simp [Written,Render.Column.lines,title,body]
  decide

private theorem packed (group : Single g) : Written (tables g xs).1.toList := by
  rw [Render.rendered]
  intro row mem
  obtain ⟨f,_,src⟩ := List.mem_flatMap.mp mem
  exact column (Render.column g f xs) group row src

private theorem library (d : Library f) (op : Single operation) (group : Single g) :
    Written (renderAll f operation g size_ mask_) := by
  have bound : Written (actuals operation g size_ mask_).toList := by
    simp [Written,actuals,op,group,number]
  have env := environment f.parameters.toList bound
  intro row mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact ordinary ((definition d).at_ i) (by decide : Single "") env

private theorem second (h : Written ws) : Single ws[1]! := by
  rw [getElem!_def]
  cases hit : ws[1]? with
  | none => exact (by decide : Single "")
  | some s => exact h.value hit

theorem lookup (h : Lookup.Expansion doc rows) (input : Written doc.header.words) : Written rows := by
  obtain ⟨r,ks,d,prep,_,lib,rfl⟩ := h
  have group : Single (Lookup.groupName doc) := (by decide : Single "_codes_").append (second input)
  have rest : Written r.plain := by
    rw [prep.1] at input
    exact (List.forall_mem_append.mp (List.forall_mem_append.mp input).1).1
  have last : Written [String.intercalate " " r.plain] := by
    simp [Written]
    exact rest.join (by decide : Single " ")
  let t := tables (Lookup.groupName doc) ks.toArray
  have a : Written t.1.toList := packed group
  have b : Written (renderAll d r.operation (Lookup.groupName doc) t.2.1 t.2.2) :=
    library lib (name prep.2) group
  exact (a.append b).append last

end Lines

end ViveProofs.Parser.Family
